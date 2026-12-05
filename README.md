# VAYU v1.0.6-rc2 (Engine 10.3) — Controlled Beta

A 142 KB C11 workflow runtime with hard client-side byte, call, and RTT budgets, SHA-256 execution receipts, MCP 2024-11-05 stdio tool calls, and durable WAL offline sync.

## Independently Verified Metrics (v1.0.6-rc2, Linux x86-64)
- Stripped LTO binary: 142,208 bytes (GCC -Os -s -flto, 0 Clang static analyzer warnings)
- Cold-start AOT: 1.353 ms vs 18.192 ms Python (13.45x faster)
- Peak RAM (RSS): 1,720 KiB vs 8,320 KiB Python (79.33% less RAM)
- Acceptance & Recovery suites: 18/18 + 18/18 PASS (Normal, ASan/UBSan, ThreadSanitizer)
- Hard fail-closed client budgets: max_wire (rc=10), max_calls (rc=9), monotonic max_rtt (rc=16)
- Canonical source SHA-256: 041f0a167346918110facb3849635eb1f9bb36ba4a4caeb1b72e7fb2a344ad48

## Build & Verify (Linux x86-64)

    gcc -std=c11 -O2 -Wall -Wextra -Werror -Wpedantic -Wstrict-prototypes -pthread vayu_compiler_v1.0.6_rc2_final_repaired.c -o vayu
    ./vayu --self-test
    python3 vayu_acceptance_suite_v1.0.6.py ./vayu

## Current Scope & Non-Goals
- Supported today: Linux x86-64, trusted plain-HTTP endpoints, and local MCP 2024-11-05 stdio servers.
- Roadmap (v1.1): Native TLS/HTTPS termination and Windows native builds.
- Intentionally flat-scalar (int64, bool, string <= 1024 B); not a multi-row SQL or JSON-array engine.

## Support & Licensing (DigiCrem)
- Community Beta: Free
- Pro & Team Support: INR 4,999/mo or $59/mo
- Commercial / Enterprise: INR 2.5L/yr or $3,000/yr
