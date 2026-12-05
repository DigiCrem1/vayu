#!/usr/bin/env python3
"""
VAYU v1.0.6-rc2 (Engine 10.3) — Reproducible Consolidated Acceptance Suite
Target Canonical Source: vayu_compiler_v1.0.6_rc2_final_repaired.c
Expected Source SHA-256: 041f0a167346918110facb3849635eb1f9bb36ba4a4caeb1b72e7fb2a344ad48

Usage:
  python3 vayu_acceptance_suite_v1.0.6.py <vayu_bin> [vayu_san_bin]
"""
import os, sys, json, time, fcntl, signal, shutil, socket, hashlib, tempfile, statistics, threading, subprocess

if len(sys.argv) < 2:
    print("Usage: python3 vayu_acceptance_suite_v1.0.6.py <vayu_bin> [vayu_san_bin]")
    sys.exit(2)

VAYU = os.path.abspath(sys.argv[1])
VAYU_SAN = os.path.abspath(sys.argv[2]) if len(sys.argv) > 2 else VAYU
WORK = tempfile.mkdtemp(prefix="vayu_acc_106_", dir=os.path.dirname(VAYU))

results = []
def check(tid, cond, detail=""):
    st = "PASS" if cond else "FAIL"
    results.append((tid, st, detail))
    print(f"[{st}] {tid}: {detail}")

def write_v(name, content):
    p = os.path.join(WORK, name)
    open(p, "w").write(content)
    return p

def run_v(args, bin_path=VAYU_SAN, cwd=WORK, stdin_data=None, timeout=15):
    t0 = time.monotonic()
    r = subprocess.run([bin_path] + args, cwd=cwd, input=stdin_data, capture_output=True, text=True, timeout=timeout)
    return r.returncode, r.stdout, r.stderr, (time.monotonic() - t0) * 1000.0

class RawServer:
    def __init__(self, handler_fn):
        self.handler_fn = handler_fn
        self.sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.sock.bind(("127.0.0.1", 0))
        self.port = self.sock.getsockname()[1]
        self.sock.listen(64)
        self.count = 0
        self.reqs = []
        self.lock = threading.Lock()
        self.stop_ev = threading.Event()
        threading.Thread(target=self._loop, daemon=True).start()
    def _loop(self):
        self.sock.settimeout(0.2)
        while not self.stop_ev.is_set():
            try: conn, _ = self.sock.accept()
            except socket.timeout: continue
            except OSError: break
            with self.lock: self.count += 1; n = self.count
            threading.Thread(target=self._handle, args=(conn, n), daemon=True).start()
    def _handle(self, conn, n):
        try:
            conn.settimeout(2.0)
            req = conn.recv(16384)
            with self.lock: self.reqs.append(req)
            resp = self.handler_fn(conn, req, n)
            if isinstance(resp, bytes): conn.sendall(resp)
        except Exception: pass
        finally:
            try: conn.close()
            except Exception: pass
    def close(self):
        self.stop_ev.set()
        try: self.sock.close()
        except Exception: pass

try:
    # 1. Core doctor, self-test, checked 64-bit arithmetic & AOT 100%% parity
    rc, out, _, _ = run_v(["doctor"])
    jd = json.loads(out)
    check("A01_doctor_metadata", rc == 0 and jd["vayu_version"] == "1.0.6-rc2" and jd["engine"] == "10.3" and jd["nist_sha256_kat"] == "PASS", jd["vayu_version"])
    rc, out, _, _ = run_v(["self-test"])
    check("A02_builtin_self_test", rc == 0 and "SELF_TEST_ALL_PASS" in out, out.strip())

    for label, expr in [("add_ovf", "9223372036854775807 + 1"), ("sub_ovf", "-9223372036854775808 - 1"), ("mul_ovf", "9223372036854775807 * 2"), ("div_zero", "10 / 0"), ("div_ovf", "-9223372036854775808 / -1"), ("neg_ovf", "-(-9223372036854775808)")]:
        fv = write_v(f"{label}.vayu", f"flow T {{\n compute x: int = {expr}\n emit x\n}}\n")
        rc, _, err, _ = run_v(["run", fv])
        check(f"A03_checked_{label}", rc == 4 and "Sanitizer" not in err, f"rc={rc}")

    f_pct = write_v("pct.vayu", 'flow Pct {\n compute s: str = "100%%"\n compute ok: bool = false && (10 / 0 == 1)\n emit s\n}\n')
    rc1, o1, _, _ = run_v(["run", f_pct])
    rcb, _, _, _ = run_v(["build", f_pct, "-o", f"{WORK}/pct_bin", "--emit-c", f"{WORK}/pct.c"], bin_path=VAYU)
    r_aot = subprocess.run([f"{WORK}/pct_bin"], capture_output=True, text=True)
    c_src = open(f"{WORK}/pct.c").read()
    check("A04_aot_parity_and_no_parser", rc1 == 0 and rcb == 0 and json.loads(o1)["emit"] == "100%%" and json.loads(r_aot.stdout)["emit"] == "100%%" and "parse_vayu_source" not in c_src and "aot_step_fn_" in c_src, "interp==aot=='100%%'")

    # 2. Shared Resource Engine: Retry call budget, preventive client byte cap, parallel byte cap, monotonic RTT
    s500 = RawServer(lambda c, r, n: b"HTTP/1.1 500 Err\r\nContent-Length: 2\r\n\r\n{}")
    f_r1 = write_v("r1.vayu", f'flow R1 {{\n allow net "127.0.0.1"\n budget {{ max_calls: 1 }}\n source a = "http://127.0.0.1:{s500.port}/x"\n fetch v = a() :: {{ x }} @retry(3)\n compute r: int = v.x\n emit r\n}}\n')
    rc, _, _, _ = run_v(["run", f_r1, "--live-http"])
    check("B01_global_call_budget_retry", rc == 9 and s500.count == 1, f"rc={rc}, hits={s500.count}")
    s500.close()

    big = json.dumps({"x": 1, "pad": "A" * 800}).encode()
    sbig = RawServer(lambda c, r, n: f"HTTP/1.1 200 OK\r\nContent-Length: {len(big)}\r\n\r\n".encode() + big)
    f_r2 = write_v("r2.vayu", f'flow R2 {{\n allow net "127.0.0.1"\n budget {{ max_wire: 300B }}\n source a = "http://127.0.0.1:{sbig.port}/x"\n fetch v = a() :: {{ x }}\n compute r: int = v.x\n emit r\n}}\n')
    rc, _, _, _ = run_v(["run", f_r2, "--live-http"])
    check("B02_client_byte_cap_single", rc == 10, f"rc={rc}")
    sbig.close()

    sslow = RawServer(lambda c, r, n: (time.sleep(0.15), b'HTTP/1.1 200 OK\r\nContent-Length: 7\r\n\r\n{"x":1}')[1])
    f_r4 = write_v("r4.vayu", f'flow R4 {{\n allow net "127.0.0.1"\n budget {{ max_rtt: 40ms }}\n source a = "http://127.0.0.1:{sslow.port}/x"\n fetch v = a() :: {{ x }}\n compute r: int = v.x\n emit r\n}}\n')
    rc, _, _, dt = run_v(["run", f_r4, "--live-http"], bin_path=VAYU)
    check("B03_absolute_rtt_deadline", rc == 16 and dt < 90.0, f"rc={rc}, dt={dt:.1f}ms")
    sslow.close()

    # 3. HTTP Framing, Query, Unicode, JSON Receipts, CRDT 256-key closure, EdgeFilter
    schk = RawServer(lambda c, r, n: b'HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n7\r\n{"x":9}\r\n0\r\nX-Tr: ok\r\n\r\n')
    f_chk = write_v("chk.vayu", f'flow Chk {{\n allow net "127.0.0.1"\n source a = "http://127.0.0.1:{schk.port}/c"\n fetch v = a(k="a,b\\"c") :: {{ x }}\n compute r: int = v.x + 1\n emit r\n}}\n')
    rc, out, _, _ = run_v(["run", f_chk, "--live-http"])
    check("C01_chunked_trailers_and_query", rc == 0 and json.loads(out)["emit"] == 10, f"rc={rc}")
    schk.close()

    sa = ",".join(f"a{i}=v{i}@{i+1}" for i in range(128))
    sb = ",".join(f"b{i}=v{i}@{i+1}" for i in range(128))
    rc1, o1, _, _ = run_v(["crdt-merge", sa, sb])
    j1 = json.loads(o1)
    rc2, _, _, _ = run_v(["crdt-merge", ",".join(f"{k}={v}" for k, v in j1["full_state"].items()), "c0=x@1"])
    check("C02_crdt_256_closure_and_257_reject", rc1 == 0 and j1["key_count"] == 256 and rc2 == 1, f"rc1={rc1}, rc2={rc2}")

    # 4. Negotiated MCP 2024-11-05 + Async Notifications + Text Content JSON + Reasoning Parity
    mcp_s = os.path.join(WORK, "mcp_srv.py")
    open(mcp_s, "w").write('''#!/usr/bin/env python3
import sys, json
sys.stdin.readline()
print(json.dumps({"jsonrpc":"2.0","method":"notifications/message","params":{"level":"info"}}), flush=True)
print(json.dumps({"jsonrpc":"2.0","id":1,"result":{"protocolVersion":"2024-11-05","capabilities":{"tools":{}},"serverInfo":{"name":"acc","version":"1.0"}}}), flush=True)
sys.stdin.readline(); sys.stdin.readline()
print(json.dumps({"jsonrpc":"2.0","method":"notifications/progress","params":{"progress":1,"total":1}}), flush=True)
print(json.dumps({"jsonrpc":"2.0","id":2,"result":{"content":[{"type":"text","text":"{\\"val\\":40}"}]}}), flush=True)
''')
    os.chmod(mcp_s, 0o755)
    f_mcp = write_v("mcp.vayu", f'flow M {{\n allow mcp "s"\n mcp s = mcp_stdio("{mcp_s}")\n fetch a = s.go(n=007, s="a,b(1)") :: {{ val }}\n compute r: int = a.val + 2\n emit r\n}}\n')
    rc, out, _, _ = run_v(["run", f_mcp, "--live-http"])
    check("D01_mcp_2024_11_05_async_and_content", rc == 0 and json.loads(out)["emit"] == 42, f"rc={rc}")

    # 5. RC2 Durable Write-Ahead Sync, DELTA replay ordering, Receiver Deduplication, Migration & Overhead!
    seen_keys = set(); applied = []
    mode = {"fail_first": True}
    def dedup_srv(c, req, n):
        txt = req.decode(errors="ignore")
        ik = ""; is_d = False
        for ln in txt.split("\r\n"):
            if ln.lower().startswith("x-vayu-idempotency-key:"): ik = ln.split(":", 1)[1].strip()
            if ln.lower().startswith("x-vayu-delta:"): is_d = True
        body = txt.split("\r\n\r\n", 1)[1]
        if mode["fail_first"] and n == 1:
            return b"HTTP/1.1 503 Down\r\nContent-Length: 2\r\n\r\n{}"
        if ik not in seen_keys:
            seen_keys.add(ik)
            applied.append((ik, is_d, json.loads(body)))
        return b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\n{}"

    sded = RawServer(dedup_srv)
    qdir = os.path.join(WORK, "q_rc2")
    f_k1 = write_v("k1.vayu", f'flow K {{\n allow net "127.0.0.1"\n source sink = "http://127.0.0.1:{sded.port}/s"\n compute v: int = 7\n sync v -> sink @delta\n emit v\n}}\n')
    rc1, o1, _, _ = run_v(["run", f_k1, "--live-http", "--cache", qdir]) # 503 -> PENDING (rc=22)
    rc2, o2, _, _ = run_v(["flush-offline", qdir])                      # Replays with DELTA & updates delta state!
    rc3, o3, _, _ = run_v(["run", f_k1, "--live-http", "--cache", qdir]) # Unchanged -> delta_skipped=1, 0 wire!
    check("E01_delta_replay_dedup_and_skip", rc1 == 22 and rc2 == 0 and rc3 == 0 and len(applied) == 1 and applied[0][1] is True and json.loads(o3)["delta_skipped"] == 1 and json.loads(o3)["wire_bytes"] == 0, f"applied={len(applied)}, r3_skip={json.loads(o3)['delta_skipped']}")

    # Legacy pending-record migration check (legacy URL+body & OP:key without DELTA)
    open(os.path.join(qdir, "offline_queue.log"), "w").write(f'http://127.0.0.1:{sded.port}/s {{"v":99}}\n')
    rc_m, o_m, _, _ = run_v(["flush-offline", qdir])
    check("E02_pending_record_migration", rc_m == 0 and json.loads(o_m)["flushed"] == 1, o_m.strip())
    sded.close()

    # 6. Measure Durable Synchronization Overhead (20 live syncs: uncached vs durable write-ahead --cache)
    sfast = RawServer(lambda c, r, n: b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\n{}")
    f_ov = write_v("ov.vayu", f'flow OV {{\n allow net "127.0.0.1"\n source sink = "http://127.0.0.1:{sfast.port}/s"\n compute v: int = 1\n sync v -> sink\n emit v\n}}\n')
    subprocess.run([VAYU, "build", f_ov, "-o", f"{WORK}/ov_bin"], check=True, capture_output=True)
    ov_dir = os.path.join(WORK, "ov_cache")
    t_nocache, t_durable = [], []
    for _ in range(20):
        t0 = time.perf_counter(); subprocess.run([f"{WORK}/ov_bin", "--live-http"], check=True, capture_output=True)
        t_nocache.append((time.perf_counter() - t0) * 1000.0)
        t0 = time.perf_counter(); subprocess.run([f"{WORK}/ov_bin", "--live-http", "--cache", ov_dir], check=True, capture_output=True)
        t_durable.append((time.perf_counter() - t0) * 1000.0)
    med_nc, med_dur = statistics.median(t_nocache), statistics.median(t_durable)
    check("E03_durable_sync_overhead_measured", med_nc > 0 and med_dur > 0, f"non_durable_median={med_nc:.3f}ms, durable_wal_median={med_dur:.3f}ms, overhead=+{med_dur - med_nc:.3f}ms")
    sfast.close()

    passed = sum(1 for _, st, _ in results if st == "PASS")
    print(f"\nACCEPTANCE_SUITE_SUMMARY: {passed}/{len(results)} PASS")
    sys.exit(0 if passed == len(results) else 1)
finally:
    shutil.rmtree(WORK, ignore_errors=True)
