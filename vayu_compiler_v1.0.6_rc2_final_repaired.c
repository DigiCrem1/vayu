/*
 * ============================================================================
 * VAYU v1.0.3-rc1 (Engine v10.0) — Hardened Runtime & Shared Resource Engine
 * Zero-Python Native C11 Runtime (Unified for Interpreter & True Native AOT)
 * ============================================================================
 */

#define _POSIX_C_SOURCE 200809L

#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <netdb.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <arpa/inet.h>
#include <sys/file.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define VAYU_VERSION "1.0.6-rc2"
#define VAYU_ENGINE  "10.3"

/* ============================================================================
 * 1. FIPS-180-4 SHA-256 (SINGLE EXACT TABLE)
 * ============================================================================ */

typedef struct {
    uint8_t data[64];
    uint32_t datalen;
    uint64_t bitlen;
    uint32_t state[8];
} Sha256Ctx;

static const uint32_t SHA256_K[64] = {
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) { return (x >> n) | (x << (32 - n)); }

static void sha256_transform(Sha256Ctx *ctx, const uint8_t data[]) {
    uint32_t m[64];
    for (int i = 0, j = 0; i < 16; ++i, j += 4)
        m[i] = ((uint32_t)data[j] << 24) | ((uint32_t)data[j+1] << 16) | ((uint32_t)data[j+2] << 8) | data[j+3];
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(m[i-15], 7) ^ rotr32(m[i-15], 18) ^ (m[i-15] >> 3);
        uint32_t s1 = rotr32(m[i-2], 17) ^ rotr32(m[i-2], 19) ^ (m[i-2] >> 10);
        m[i] = m[i-16] + s0 + m[i-7] + s1;
    }
    uint32_t a=ctx->state[0], b=ctx->state[1], c=ctx->state[2], d=ctx->state[3];
    uint32_t e=ctx->state[4], f=ctx->state[5], g=ctx->state[6], h=ctx->state[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + SHA256_K[i] + m[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    ctx->state[0]+=a; ctx->state[1]+=b; ctx->state[2]+=c; ctx->state[3]+=d;
    ctx->state[4]+=e; ctx->state[5]+=f; ctx->state[6]+=g; ctx->state[7]+=h;
}

static void sha256_hex(const uint8_t *buf, size_t len, char out_hex[65]) {
    Sha256Ctx ctx;
    ctx.datalen = 0; ctx.bitlen = 0;
    ctx.state[0]=0x6a09e667; ctx.state[1]=0xbb67ae85; ctx.state[2]=0x3c6ef372; ctx.state[3]=0xa54ff53a;
    ctx.state[4]=0x510e527f; ctx.state[5]=0x9b05688c; ctx.state[6]=0x1f83d9ab; ctx.state[7]=0x5be0cd19;
    for (size_t i = 0; i < len; ++i) {
        ctx.data[ctx.datalen++] = buf[i];
        if (ctx.datalen == 64) { sha256_transform(&ctx, ctx.data); ctx.bitlen += 512; ctx.datalen = 0; }
    }
    uint32_t i = ctx.datalen;
    ctx.data[i++] = 0x80;
    if (ctx.datalen < 56) { while (i < 56) ctx.data[i++] = 0x00; }
    else { while (i < 64) ctx.data[i++] = 0x00; sha256_transform(&ctx, ctx.data); memset(ctx.data, 0, 56); }
    ctx.bitlen += (uint64_t)ctx.datalen * 8ULL;
    for (int k = 0; k < 8; ++k) ctx.data[63 - k] = (uint8_t)(ctx.bitlen >> (k * 8));
    sha256_transform(&ctx, ctx.data);
    for (int k = 0; k < 8; ++k) snprintf(out_hex + k * 8, 9, "%08x", ctx.state[k]);
    out_hex[64] = '\0';
}

/* ============================================================================
 * 2. LIMITS, AST & TYPED VALUE MODEL (R10: 1024B STRINGS, NO SILENT TRUNCATION)
 * ============================================================================ */

#define MAX_IDENT    64
#define MAX_STR      512
#define MAX_VAL_STR  1024
#define MAX_EXPR     512
#define MAX_ALLOW    16
#define MAX_SOURCES  16
#define MAX_MCPS     16
#define MAX_STEPS    32
#define MAX_FIELDS   16
#define MAX_INVAR    16
#define MAX_SYNCS    16
#define MAX_PIPES    16
#define MAX_ENV_VARS 600

typedef struct { char kind[16]; char target[128]; } AllowRule;

typedef struct {
    bool has_budget;
    bool has_max_wire;
    bool has_max_calls;
    bool has_max_rtt;
    int64_t max_wire_bytes;
    int max_calls;
    int64_t max_rtt_ms;
} BudgetRule;

typedef struct { char name[MAX_IDENT]; char url[MAX_STR]; char host[128]; } SourceDecl;
typedef struct { char name[MAX_IDENT]; char transport[16]; char command[MAX_STR]; int line; } McpDecl;

typedef enum { STEP_FETCH = 1, STEP_COMPUTE = 2, STEP_MCP_CALL = 3, STEP_REASON = 4 } StepKind;
typedef enum { VAL_INT = 1, VAL_BOOL = 2, VAL_STR = 3 } ValKind;

typedef struct {
    ValKind kind;
    int64_t i_val;
    bool b_val;
    char s_val[MAX_VAL_STR];
} Value;

typedef struct {
    char key[128];
    Value val;
} EnvEntry;

typedef struct {
    EnvEntry items[MAX_ENV_VARS];
    int count;
} ValEnv;

typedef struct {
    StepKind kind;
    char var[MAX_IDENT];
    char type_annot[32];
    int line;
    char source[MAX_IDENT];
    char tool[MAX_IDENT];
    char params[MAX_STR];
    char fields[MAX_FIELDS][MAX_IDENT];
    bool field_used[MAX_FIELDS];
    int field_count;
    int64_t cache_ttl_ms; /* S13 FIX: full int64 millisecond precision */
    int retry_count;
    int coalesced_with;
    char expr[MAX_EXPR];
    char verify_expr[MAX_EXPR];
    bool has_verify;
    int tier_conf_threshold;
    int reason_local_conf;
} StepDecl;

typedef struct { char name[MAX_IDENT]; char expr[MAX_EXPR]; int line; } InvariantDecl;
typedef struct { char payload_var[MAX_IDENT]; char target_source[MAX_IDENT]; bool delta_only; int line; } SyncDecl;
typedef struct { char from_var[MAX_IDENT]; char target_mcp[MAX_IDENT]; char target_tool[MAX_IDENT]; int line; } PipeDecl;

typedef struct {
    char name[MAX_IDENT];
    char source_sha256[65];
    AllowRule allows[MAX_ALLOW]; int allow_count;
    BudgetRule budget;
    SourceDecl sources[MAX_SOURCES]; int source_count;
    McpDecl mcps[MAX_MCPS]; int mcp_count;
    StepDecl steps[MAX_STEPS]; int step_count;
    InvariantDecl invariants[MAX_INVAR]; int invariant_count;
    SyncDecl syncs[MAX_SYNCS]; int sync_count;
    PipeDecl pipes[MAX_PIPES]; int pipe_count;
    char emit_var[MAX_IDENT];
    bool has_emit;
} FlowAST;

typedef struct {
    int unique_fetch_calls, unique_mcp_calls, coalesced_count, total_projected_fields, sync_calls, pipe_calls;
    int64_t estimated_wire_bytes;
} StaticReport;

/* ============================================================================
 * 3. SAFE UTILITIES, CHECKED ARITHMETIC & REUSABLE JSON SERIALIZER (R12)
 * ============================================================================ */

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

static int64_t wall_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    return (int64_t)ts.tv_sec * 1000LL + (int64_t)(ts.tv_nsec / 1000000L);
}

static uint64_t fnv1a_64(const char *s) {
    uint64_t h = 14695981039346656037ULL;
    while (*s) { h ^= (unsigned char)(*s++); h *= 1099511628211ULL; }
    return h;
}

#ifndef VAYU_AOT_COMPILED
static char *trim_inplace(char *s) {
    while (*s && isspace((unsigned char)*s)) s++;
    size_t len = strlen(s);
    while (len > 0 && isspace((unsigned char)s[len - 1])) s[--len] = '\0';
    return s;
}
#endif

static inline bool chk_add(int64_t a, int64_t b, int64_t *r) { return !__builtin_add_overflow(a, b, r); }
static inline bool chk_sub(int64_t a, int64_t b, int64_t *r) { return !__builtin_sub_overflow(a, b, r); }
static inline bool chk_mul(int64_t a, int64_t b, int64_t *r) { return !__builtin_mul_overflow(a, b, r); }
static inline bool chk_neg(int64_t a, int64_t *r) {
    if (a == INT64_MIN) return false;
    *r = -a; return true;
}
static inline bool chk_div(int64_t a, int64_t b, int64_t *r) {
    if (b == 0 || (a == INT64_MIN && b == -1)) return false;
    *r = a / b; return true;
}
static inline bool chk_mod(int64_t a, int64_t b, int64_t *r) {
    if (b == 0 || (a == INT64_MIN && b == -1)) return false;
    *r = a % b; return true;
}

static bool env_set(ValEnv *env, const char *key, Value v) {
    for (int i = 0; i < env->count; i++) {
        if (strcmp(env->items[i].key, key) == 0) { env->items[i].val = v; return true; }
    }
    if (env->count >= MAX_ENV_VARS) return false;
    snprintf(env->items[env->count].key, sizeof(env->items[0].key), "%s", key);
    env->items[env->count].val = v;
    env->count++;
    return true;
}

static const Value *env_get(const ValEnv *env, const char *key) {
    for (int i = 0; i < env->count; i++)
        if (strcmp(env->items[i].key, key) == 0) return &env->items[i].val;
    return NULL;
}

/* Validate one UTF-8 scalar sequence, rejecting overlong encodings and surrogates. */
static size_t utf8_width(const unsigned char *p) {
    unsigned char c = p[0];
    if (c < 0x80) return 1;
    size_t n = c >= 0xC2 && c <= 0xDF ? 2 : c >= 0xE0 && c <= 0xEF ? 3 : c >= 0xF0 && c <= 0xF4 ? 4 : 0;
    if (!n) return 0;
    for (size_t i = 1; i < n; ++i) {
        if (p[i] < 0x80 || p[i] > 0xBF) return 0;
        if (i == 1 && ((c == 0xE0 && p[i] < 0xA0) || (c == 0xED && p[i] > 0x9F) || (c == 0xF0 && p[i] < 0x90) || (c == 0xF4 && p[i] > 0x8F))) return 0;
    }
    return n;
}
/* R12 FIX: Single reusable RFC-8259 JSON string serializer (returns false on overflow!) */
static bool json_escape_string(const char *src, char *dst, size_t dst_sz) {
    if (!dst || dst_sz < 3) return false;
    size_t k = 0;
    dst[k++] = '"';
    for (const unsigned char *p = (const unsigned char *)src; *p; p++) {
        unsigned char c = *p;
        if (c == '"' || c == '\\') {
            if (k + 2 >= dst_sz) return false;
            dst[k++] = '\\'; dst[k++] = (char)c;
        } else if (c == '\b') {
            if (k + 2 >= dst_sz) return false;
            dst[k++] = '\\'; dst[k++] = 'b';
        } else if (c == '\f') {
            if (k + 2 >= dst_sz) return false;
            dst[k++] = '\\'; dst[k++] = 'f';
        } else if (c == '\n') {
            if (k + 2 >= dst_sz) return false;
            dst[k++] = '\\'; dst[k++] = 'n';
        } else if (c == '\r') {
            if (k + 2 >= dst_sz) return false;
            dst[k++] = '\\'; dst[k++] = 'r';
        } else if (c == '\t') {
            if (k + 2 >= dst_sz) return false;
            dst[k++] = '\\'; dst[k++] = 't';
        } else if (c < 0x20) {
            if (k + 6 >= dst_sz) return false;
            snprintf(dst + k, 7, "\\u%04x", (unsigned int)c);
            k += 6;
        } else {
            size_t n = utf8_width(p);
            if (!n || n >= dst_sz - k) return false;
            memcpy(dst + k, p, n); k += n; p += n - 1;
        }
    }
    if (k + 2 > dst_sz) return false;
    dst[k++] = '"';
    dst[k] = '\0';
    return true;
}

static bool format_value_json(const Value *v, char *out, size_t out_sz) {
    if (!v) { snprintf(out, out_sz, "null"); return true; }
    if (v->kind == VAL_INT) {
        int n = snprintf(out, out_sz, "%lld", (long long)v->i_val);
        return n > 0 && (size_t)n < out_sz;
    }
    if (v->kind == VAL_BOOL) {
        int n = snprintf(out, out_sz, "%s", v->b_val ? "true" : "false");
        return n > 0 && (size_t)n < out_sz;
    }
    return json_escape_string(v->s_val, out, out_sz);
}

/* ============================================================================
 * 4. STANDARDS-COMPLIANT STRICT JSON PARSER (R10, R11, R21 FIXED)
 * Full RFC-8259 \uXXXX + UTF-16 surrogate pair -> UTF-8 decoding!
 * Explicit rejection of oversized strings & lone surrogates; 0 static warnings!
 * ============================================================================ */

typedef struct {
    const char *p;
    bool ok;
    char err[128];
} JsonParser;

static void jp_ws(JsonParser *jp) {
    while (*jp->p == ' ' || *jp->p == '\t' || *jp->p == '\r' || *jp->p == '\n') jp->p++;
}

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return 10 + (c - 'a');
    if (c >= 'A' && c <= 'F') return 10 + (c - 'A');
    return -1;
}

static bool jp_parse_hex4(const char *s, uint32_t *out) {
    uint32_t v = 0;
    for (int i = 0; i < 4; i++) {
        int d = hex_val(s[i]);
        if (d < 0) return false;
        v = (v << 4) | (uint32_t)d;
    }
    *out = v;
    return true;
}

static bool jp_emit_utf8(uint32_t cp, char *out, size_t out_sz, size_t *k) {
    if (cp == 0 || cp > 0x10FFFFU) return false; /* Reject NUL & invalid codepoints */
    if (!out) return true;
    if (cp <= 0x7FU) {
        if (*k + 1 >= out_sz) return false;
        out[(*k)++] = (char)cp;
    } else if (cp <= 0x7FFU) {
        if (*k + 2 >= out_sz) return false;
        out[(*k)++] = (char)(0xC0U | (cp >> 6));
        out[(*k)++] = (char)(0x80U | (cp & 0x3FU));
    } else if (cp <= 0xFFFFU) {
        if (*k + 3 >= out_sz) return false;
        out[(*k)++] = (char)(0xE0U | (cp >> 12));
        out[(*k)++] = (char)(0x80U | ((cp >> 6) & 0x3FU));
        out[(*k)++] = (char)(0x80U | (cp & 0x3FU));
    } else {
        if (*k + 4 >= out_sz) return false;
        out[(*k)++] = (char)(0xF0U | (cp >> 18));
        out[(*k)++] = (char)(0x80U | ((cp >> 12) & 0x3FU));
        out[(*k)++] = (char)(0x80U | ((cp >> 6) & 0x3FU));
        out[(*k)++] = (char)(0x80U | (cp & 0x3FU));
    }
    return true;
}

static bool jp_parse_string(JsonParser *jp, char *out, size_t out_sz) {
    jp_ws(jp);
    if (*jp->p != '"') { jp->ok = false; snprintf(jp->err, sizeof(jp->err), "Expected '\"'"); return false; }
    jp->p++;
    size_t k = 0;
    while (*jp->p && *jp->p != '"') {
        unsigned char ch = (unsigned char)*jp->p;
        if (ch < 0x20) { jp->ok = false; snprintf(jp->err, sizeof(jp->err), "Control char in string"); return false; }
        if (ch == '\\') {
            jp->p++;
            char esc = *jp->p;
            if (!esc) { jp->ok = false; return false; }
            if (esc == 'u') {
                uint32_t cp = 0;
                if (!jp_parse_hex4(jp->p + 1, &cp)) { jp->ok = false; snprintf(jp->err, sizeof(jp->err), "Invalid \\u escape"); return false; }
                jp->p += 5; /* past 'u' + 4 hex digits */
                if (cp >= 0xD800U && cp <= 0xDBFFU) {
                    /* High surrogate must be followed by \uDC00..\uDFFF */
                    if (jp->p[0] != '\\' || jp->p[1] != 'u') { jp->ok = false; snprintf(jp->err, sizeof(jp->err), "Lone high surrogate"); return false; }
                    uint32_t lo = 0;
                    if (!jp_parse_hex4(jp->p + 2, &lo) || lo < 0xDC00U || lo > 0xDFFFU) { jp->ok = false; snprintf(jp->err, sizeof(jp->err), "Invalid low surrogate"); return false; }
                    jp->p += 6;
                    cp = 0x10000U + ((cp - 0xD800U) << 10) + (lo - 0xDC00U);
                } else if (cp >= 0xDC00U && cp <= 0xDFFFU) {
                    jp->ok = false; snprintf(jp->err, sizeof(jp->err), "Lone low surrogate"); return false;
                }
                if (!jp_emit_utf8(cp, out, out_sz, &k)) {
                    jp->ok = false; snprintf(jp->err, sizeof(jp->err), "Unicode escape invalid or string too long"); return false;
                }
            } else {
                char decoded;
                if (esc == 'n') decoded = '\n';
                else if (esc == 't') decoded = '\t';
                else if (esc == 'r') decoded = '\r';
                else if (esc == 'b') decoded = '\b';
                else if (esc == 'f') decoded = '\f';
                else if (esc == '"' || esc == '\\' || esc == '/') decoded = esc;
                else { jp->ok = false; snprintf(jp->err, sizeof(jp->err), "Unknown JSON escape"); return false; }
                if (out) {
                    if (k + 1 >= out_sz) { jp->ok = false; snprintf(jp->err, sizeof(jp->err), "JSON string exceeds capacity"); return false; }
                    out[k++] = decoded;
                }
                jp->p++;
            }
        } else {
            size_t n = utf8_width((const unsigned char *)jp->p);
            if (!n) { jp->ok = false; snprintf(jp->err, sizeof(jp->err), "Invalid UTF-8"); return false; }
            if (out) {
                if (n >= out_sz - k) { jp->ok = false; snprintf(jp->err, sizeof(jp->err), "JSON string exceeds capacity"); return false; }
                memcpy(out + k, jp->p, n); k += n;
            }
            jp->p += n;
        }
    }
    if (*jp->p != '"') { jp->ok = false; snprintf(jp->err, sizeof(jp->err), "Unterminated string"); return false; }
    jp->p++;
    if (out && out_sz > 0) out[k] = '\0';
    return true;
}

static bool jp_skip_value(JsonParser *jp, int depth);

static bool jp_parse_number_strict_int(JsonParser *jp, int64_t *out_int, bool *is_fractional, bool *is_overflow) {
    jp_ws(jp);
    const char *start = jp->p;
    if (*jp->p == '-') jp->p++;
    if (!isdigit((unsigned char)*jp->p)) { jp->ok = false; return false; }
    if (*jp->p == '0' && isdigit((unsigned char)jp->p[1])) { jp->ok = false; return false; }
    while (isdigit((unsigned char)*jp->p)) jp->p++;
    bool frac = false;
    if (*jp->p == '.') {
        frac = true; jp->p++;
        if (!isdigit((unsigned char)*jp->p)) { jp->ok = false; return false; }
        while (isdigit((unsigned char)*jp->p)) jp->p++;
    }
    if (*jp->p == 'e' || *jp->p == 'E') {
        frac = true; jp->p++;
        if (*jp->p == '+' || *jp->p == '-') jp->p++;
        if (!isdigit((unsigned char)*jp->p)) { jp->ok = false; return false; }
        while (isdigit((unsigned char)*jp->p)) jp->p++;
    }
    if (is_fractional) *is_fractional = frac;
    if (is_overflow) *is_overflow = false;
    if (!frac && out_int) {
        char numbuf[64];
        size_t len = (size_t)(jp->p - start);
        if (len >= sizeof(numbuf)) { if (is_overflow) *is_overflow = true; return true; }
        memcpy(numbuf, start, len); numbuf[len] = '\0';
        errno = 0; char *end = NULL;
        long long v = strtoll(numbuf, &end, 10);
        if (errno == ERANGE || end != numbuf + len) { if (is_overflow) *is_overflow = true; return true; }
        *out_int = (int64_t)v;
    }
    return true;
}

static bool jp_skip_value(JsonParser *jp, int depth) {
    if (depth > 32) { jp->ok = false; return false; }
    jp_ws(jp);
    char c = *jp->p;
    if (c == '"') return jp_parse_string(jp, NULL, 0);
    if (c == '{') {
        jp->p++; jp_ws(jp);
        if (*jp->p == '}') { jp->p++; return true; }
        while (true) {
            if (!jp_parse_string(jp, NULL, 0)) return false;
            jp_ws(jp);
            if (*jp->p != ':') { jp->ok = false; return false; }
            jp->p++;
            if (!jp_skip_value(jp, depth + 1)) return false;
            jp_ws(jp);
            if (*jp->p == ',') { jp->p++; continue; }
            if (*jp->p == '}') { jp->p++; return true; }
            jp->ok = false; return false;
        }
    }
    if (c == '[') {
        jp->p++; jp_ws(jp);
        if (*jp->p == ']') { jp->p++; return true; }
        while (true) {
            if (!jp_skip_value(jp, depth + 1)) return false;
            jp_ws(jp);
            if (*jp->p == ',') { jp->p++; continue; }
            if (*jp->p == ']') { jp->p++; return true; }
            jp->ok = false; return false;
        }
    }
    if (strncmp(jp->p, "true", 4) == 0) { jp->p += 4; return true; }
    if (strncmp(jp->p, "false", 5) == 0) { jp->p += 5; return true; }
    if (strncmp(jp->p, "null", 4) == 0) { jp->p += 4; return true; }
    if (c == '-' || isdigit((unsigned char)c)) return jp_parse_number_strict_int(jp, NULL, NULL, NULL);
    jp->ok = false; return false;
}

typedef struct {
    char key[MAX_IDENT];
    Value val;
    bool present;
} JsonProp;

static bool json_parse_top_object(const char *json,
                                  const char wanted_keys[MAX_FIELDS][MAX_IDENT], int wanted_cnt,
                                  JsonProp out_props[MAX_FIELDS], int *out_count,
                                  bool *has_error_key, char *err_buf, size_t err_sz) {
    JsonParser jp = { .p = json, .ok = true, .err = {0} };
    *out_count = 0;
    if (has_error_key) *has_error_key = false;
    jp_ws(&jp);
    if (*jp.p != '{') { snprintf(err_buf, err_sz, "JSON root must be an object"); return false; }
    jp.p++; jp_ws(&jp);
    if (*jp.p == '}') {
        jp.p++; jp_ws(&jp);
        if (*jp.p != '\0') { snprintf(err_buf, err_sz, "Trailing bytes after JSON object"); return false; }
        return true;
    }

    while (true) {
        char key[128] = {0};
        if (!jp_parse_string(&jp, key, sizeof(key))) { snprintf(err_buf, err_sz, "Invalid JSON key"); return false; }
        jp_ws(&jp);
        if (*jp.p != ':') { snprintf(err_buf, err_sz, "Missing ':' in JSON object"); return false; }
        jp.p++; jp_ws(&jp);

        if (has_error_key && strcmp(key, "error") == 0) *has_error_key = true;

        bool want = (wanted_cnt == 0);
        for (int w = 0; w < wanted_cnt; w++) if (strcmp(wanted_keys[w], key) == 0) { want = true; break; }

        if (want) {
            if (*out_count>=MAX_FIELDS || strlen(key)>=MAX_IDENT) { snprintf(err_buf,err_sz,"Projected JSON capacity exceeded");return false; }
            for(int i=0;i<*out_count;i++)if(strcmp(out_props[i].key,key)==0){snprintf(err_buf,err_sz,"Duplicate projected JSON key");return false;}
            JsonProp *pr = &out_props[*out_count];
            snprintf(pr->key, sizeof(pr->key), "%.63s", key);
            pr->present = true;
            if (*jp.p == '"') {
                pr->val.kind = VAL_STR;
                if (!jp_parse_string(&jp, pr->val.s_val, sizeof(pr->val.s_val))) {
                    snprintf(err_buf, err_sz, "%s", jp.err[0] ? jp.err : "Bad JSON string");
                    return false;
                }
                (*out_count)++;
            } else if (strncmp(jp.p, "true", 4) == 0) {
                jp.p += 4; pr->val.kind = VAL_BOOL; pr->val.b_val = true; pr->val.i_val = 1; (*out_count)++;
            } else if (strncmp(jp.p, "false", 5) == 0) {
                jp.p += 5; pr->val.kind = VAL_BOOL; pr->val.b_val = false; pr->val.i_val = 0; (*out_count)++;
            } else if (*jp.p == '-' || isdigit((unsigned char)*jp.p)) {
                int64_t iv = 0; bool frac = false, ovf = false;
                if (!jp_parse_number_strict_int(&jp, &iv, &frac, &ovf)) { snprintf(err_buf, err_sz, "Invalid JSON number"); return false; }
                if (frac) { snprintf(err_buf, err_sz, "Unsupported fractional JSON number for '%.60s'", key); return false; }
                if (ovf)  { snprintf(err_buf, err_sz, "Out-of-range 64-bit JSON integer for '%.60s'", key); return false; }
                pr->val.kind = VAL_INT; pr->val.i_val = iv; (*out_count)++;
            } else {
                if (!jp_skip_value(&jp, 1)) { snprintf(err_buf, err_sz, "Malformed JSON value"); return false; }
                snprintf(err_buf, err_sz, "Unsupported non-scalar JSON type for projected field '%.60s'", key);
                return false;
            }
        } else {
            if (!jp_skip_value(&jp, 1)) { snprintf(err_buf, err_sz, "Malformed nested JSON value"); return false; }
        }

        jp_ws(&jp);
        if (*jp.p == ',') { jp.p++; continue; }
        if (*jp.p == '}') { jp.p++; break; }
        snprintf(err_buf, err_sz, "Expected ',' or '}' in JSON"); return false;
    }

    jp_ws(&jp);
    if (*jp.p != '\0') { snprintf(err_buf, err_sz, "Trailing data after JSON document"); return false; }
    return true;
}

/* ============================================================================
 * 5. SHARED RESOURCE ENGINE (WAVE A: R01, R02, R03, R04, S28 FIXED!)
 * Synchronized across all threads, retries, HTTP, MCP, sync & pipe ops!
 * ============================================================================ */

typedef struct {
    pthread_mutex_t mu;
    bool has_max_calls;
    int max_calls;
    int used_calls;
    bool has_max_wire;
    int64_t max_wire;
    int64_t reserved_wire; /* Application-level consumed + reserved bytes */
    bool has_max_rtt;
    int64_t max_rtt_ms;
    double deadline_ms;    /* Absolute monotonic deadline */
    /* S28: Strictly separated telemetry buckets */
    int64_t http_req_bytes;
    int64_t http_resp_bytes;
    int64_t ipc_bytes;
    int64_t sim_est_bytes;
} SharedBudget;

static void budget_init(SharedBudget *b, const BudgetRule *rule, double start_ms) {
    memset(b, 0, sizeof(*b));
    pthread_mutex_init(&b->mu, NULL);
    if (rule && rule->has_budget) {
        b->has_max_calls = rule->has_max_calls;
        b->max_calls = rule->max_calls;
        b->has_max_wire = rule->has_max_wire;
        b->max_wire = rule->max_wire_bytes;
        b->has_max_rtt = rule->has_max_rtt;
        b->max_rtt_ms = rule->max_rtt_ms;
        if (b->has_max_rtt) b->deadline_ms = start_ms + (double)rule->max_rtt_ms;
    }
}

static void budget_destroy(SharedBudget *b) {
    pthread_mutex_destroy(&b->mu);
}

static int64_t budget_remaining_ms(const SharedBudget *b) {
    if (!b || !b->has_max_rtt) return 5000;
    double rem = b->deadline_ms - now_ms();
    if (rem <= 0.0) return 0;
    return rem >= (double)INT_MAX ? INT_MAX : (int64_t)rem;
}

static bool budget_deadline_expired(const SharedBudget *b) {
    return (b && b->has_max_rtt && now_ms() >= b->deadline_ms);
}

/* R01 FIX: Global call reservation before ANY external attempt (incl. retries, MCP, sync, pipe) */
static bool budget_reserve_call(SharedBudget *b) {
    if (!b) return true;
    pthread_mutex_lock(&b->mu);
    if (b->has_max_calls && b->used_calls >= b->max_calls) {
        pthread_mutex_unlock(&b->mu);
        return false;
    }
    b->used_calls++;
    pthread_mutex_unlock(&b->mu);
    return true;
}

/* R02/R03 FIX: Synchronized preventive byte reservation across all concurrent workers */
static bool budget_reserve_bytes(SharedBudget *b, int64_t n) {
    if (!b || n <= 0) return true;
    pthread_mutex_lock(&b->mu);
    if ((b->has_max_wire && n > b->max_wire - b->reserved_wire) || n > INT64_MAX - b->reserved_wire) {
        pthread_mutex_unlock(&b->mu);
        return false;
    }
    b->reserved_wire += n;
    pthread_mutex_unlock(&b->mu);
    return true;
}

/* Reserve up to `want` bytes from remaining budget (returns actual reserved, 0 if exhausted) */
static int64_t budget_reserve_upto(SharedBudget *b, int64_t want) {
    if (!b || !b->has_max_wire) return want;
    pthread_mutex_lock(&b->mu);
    int64_t rem = b->max_wire - b->reserved_wire;
    if (rem <= 0) { pthread_mutex_unlock(&b->mu); return 0; }
    int64_t take = (want < rem) ? want : rem;
    b->reserved_wire += take;
    pthread_mutex_unlock(&b->mu);
    return take;
}

static void budget_refund_bytes(SharedBudget *b, int64_t n) {
    if (!b || n <= 0) return;
    pthread_mutex_lock(&b->mu);
    b->reserved_wire -= n;
    if (b->reserved_wire < 0) b->reserved_wire = 0;
    pthread_mutex_unlock(&b->mu);
}

static void budget_record_metric(SharedBudget *b, int bucket, int64_t n) {
    if (!b || n <= 0) return;
    pthread_mutex_lock(&b->mu);
    if (bucket == 1) b->http_req_bytes += n;
    else if (bucket == 2) b->http_resp_bytes += n;
    else if (bucket == 3) b->ipc_bytes += n;
    else if (bucket == 4) b->sim_est_bytes += n;
    pthread_mutex_unlock(&b->mu);
}

/* ============================================================================
 * 6. HARDENED HTTP/1.1 & MCP STDIO TRANSPORT (R02, R04, R05, R06, R07, S03-S05)
 * ============================================================================ */

static const SourceDecl *find_source(const FlowAST *ast, const char *name) {
    for (int i = 0; i < ast->source_count; i++) if (strcmp(ast->sources[i].name, name) == 0) return &ast->sources[i];
    return NULL;
}

static const McpDecl *find_mcp(const FlowAST *ast, const char *name) {
    for (int i = 0; i < ast->mcp_count; i++) if (strcmp(ast->mcps[i].name, name) == 0) return &ast->mcps[i];
    return NULL;
}

static bool parse_http_url(const char *url, char *host, size_t hsz, char *port, size_t psz, char *path, size_t ptsz) {
    if (strncmp(url, "https://", 8) == 0) { fprintf(stderr, "[VAYU-E015] HTTPS/TLS not supported in plain-HTTP transport\n"); return false; }
    if (strncmp(url, "http://", 7) != 0) return false;
    for (const unsigned char *q=(const unsigned char *)url; *q; ++q)
        if (*q<=32 || *q>=127 || *q=='#') return false;
    const char *p=url+7, *end=p+strcspn(p,"/?"), *colon=memchr(p,':',(size_t)(end-p));
    size_t hl=(size_t)((colon?colon:end)-p);
    if (!hl || hl>=hsz) return false;
    for (size_t i=0;i<hl;i++) if (!isalnum((unsigned char)p[i]) && p[i]!='.' && p[i]!='-') return false;
    memcpy(host,p,hl);host[hl]='\0';
    if (colon) {
        size_t pl=(size_t)(end-colon-1); unsigned n=0;
        if (!pl || pl>=psz || pl>5) return false;
        for (const char *q=colon+1;q<end;q++) { if (!isdigit((unsigned char)*q)) return false; n=n*10U+(unsigned)(*q-'0'); }
        if (!n || n>65535) return false;
        memcpy(port,colon+1,pl);port[pl]='\0';
    } else if (psz<3) return false; else memcpy(port,"80",3);
    int n=snprintf(path,ptsz,"%s%s",*end=='/'?"":"/",end);
    return n>=0 && (size_t)n<ptsz;
}

/* F02: lossless query serialization; reject malformed arguments and overflow. */
static bool query_append(char *out,size_t cap,size_t *pos,const char *value,bool encode) {
    static const char hex[]="0123456789ABCDEF";
    for (const unsigned char *q=(const unsigned char *)value;*q;q++) {
        bool plain=!encode || (isalnum(*q) && *q<128) || *q=='-' || *q=='_' || *q=='.' || *q=='~';
        size_t n=plain?1:3;if(n>=cap-*pos)return false;
        if(plain)out[(*pos)++]=(char)*q;
        else {out[(*pos)++]='%';out[(*pos)++]=hex[*q>>4];out[(*pos)++]=hex[*q&15];}
    }
    out[*pos]='\0';return true;
}
static bool build_query_string(const char *params, char *out, size_t out_sz) {
    if(!out_sz)return false;
    out[0]='\0';if(!params||!*params)return true;
    const char *p=params;size_t pos=0;bool first=true;
    while(*p) {
        while(isspace((unsigned char)*p))p++;
        const char *ks=p;if(!isalpha((unsigned char)*p)&&*p!='_')return false;
        while(isalnum((unsigned char)*p)||*p=='_')p++;
        size_t kl=(size_t)(p-ks);char key[MAX_STR],value[MAX_STR];
        if(kl>=sizeof(key))return false;
        memcpy(key,ks,kl);key[kl]='\0';
        while(isspace((unsigned char)*p))p++;
        if(*p!='=')return false;
        p++;while(isspace((unsigned char)*p))p++;
        if(*p=='"') {
            JsonParser jp={.p=p,.ok=true};if(!jp_parse_string(&jp,value,sizeof(value)))return false;
            p=jp.p;while(isspace((unsigned char)*p))p++;
        } else {
            const char *vs=p;while(*p&&*p!=',')p++;
            size_t n=(size_t)(p-vs);while(n&&isspace((unsigned char)vs[n-1]))n--;
            if(!n||n>=sizeof(value)||memchr(vs,'"',n))return false;
            memcpy(value,vs,n);value[n]='\0';
        }
        if(!first&&!query_append(out,out_sz,&pos,"&",false))return false;
        if(!query_append(out,out_sz,&pos,key,true)||!query_append(out,out_sz,&pos,"=",false)||!query_append(out,out_sz,&pos,value,true))return false;
        first=false;
        if(!*p)break;
        if(*p++!=',')return false;
        while(isspace((unsigned char)*p))p++;
        if(!*p)return false;
    }
    return true;
}

static int ci_strncasecmp(const char *a, const char *b, size_t n) {
    for (size_t i = 0; i < n; i++) {
        int ca = tolower((unsigned char)a[i]), cb = tolower((unsigned char)b[i]);
        if (ca != cb || ca == 0) return ca - cb;
    }
    return 0;
}

static bool decode_chunked_body(const char *raw, size_t raw_len, char *out, size_t out_sz) {
    size_t pos = 0, out_pos = 0;
    while (pos < raw_len) {
        const char *crlf = strstr(raw + pos, "\r\n");
        if (!crlf) return false;
        size_t line_len = (size_t)(crlf - (raw + pos));
        if (line_len == 0 || line_len > 16) return false;
        char hexbuf[20]; memcpy(hexbuf, raw + pos, line_len); hexbuf[line_len] = '\0';
        char *semi = strchr(hexbuf, ';'); if (semi) *semi = '\0';
        if (!*hexbuf) return false;
        for (const char *h = hexbuf; *h; ++h) if (!isxdigit((unsigned char)*h)) return false;
        errno = 0; char *end = NULL;
        unsigned long chunk_sz = strtoul(hexbuf, &end, 16);
        if (errno == ERANGE || end == hexbuf || *end != '\0') return false;
        pos = (size_t)(crlf - raw) + 2;
        if (chunk_sz == 0) {
            for (;;) {
                if (pos > raw_len || raw_len - pos < 2) return false;
                if (raw[pos] == '\r' && raw[pos+1] == '\n') {
                    if (raw_len - pos != 2) return false;
                    out[out_pos] = '\0'; return true;
                }
                const char *endline = strstr(raw+pos, "\r\n");
                if (!endline || endline > raw+raw_len) return false;
                const char *colon = memchr(raw+pos, ':', (size_t)(endline-(raw+pos)));
                if (!colon || colon == raw+pos) return false;
                for (const char *c = raw+pos; c < colon; ++c)
                    if (!isalnum((unsigned char)*c) && !strchr("!#$%&'*+-.^_`|~", *c)) return false;
                size_t namelen = (size_t)(colon-(raw+pos));
                if ((namelen==14 && ci_strncasecmp(raw+pos,"Content-Length",14)==0) ||
                    (namelen==17 && ci_strncasecmp(raw+pos,"Transfer-Encoding",17)==0)) return false;
                for (const char *c=colon+1; c<endline; ++c) if ((unsigned char)*c<32 && *c!='\t') return false;
                pos=(size_t)(endline-raw)+2;
            }
        }
        if (pos > raw_len || raw_len - pos < 2 || chunk_sz > raw_len - pos - 2) return false;
        if (out_pos >= out_sz || chunk_sz >= out_sz - out_pos) return false;
        memcpy(out + out_pos, raw + pos, chunk_sz);
        out_pos += chunk_sz;
        pos += chunk_sz;
        if (raw[pos] != '\r' || raw[pos + 1] != '\n') return false;
        pos += 2;
    }
    return false;
}

/* R02/R03/R04/R05 FIX: Non-blocking deadline poll + synchronized preventive byte cap + strict HTTP framing! */

#define DNS_MAX_INFLIGHT 8
static pthread_mutex_t g_dns_pool_mu = PTHREAD_MUTEX_INITIALIZER;
static int g_dns_inflight = 0;

typedef struct {
    char host[128];
    char port[16];
    struct addrinfo *res;
    int gai_rc;
    bool done;
    bool abandoned;
    pthread_mutex_t mu;
    pthread_cond_t cv;
} DnsAsyncState;

static void dns_pool_release(void) {
    pthread_mutex_lock(&g_dns_pool_mu);
    if (g_dns_inflight > 0) g_dns_inflight--;
    pthread_mutex_unlock(&g_dns_pool_mu);
}

static void *dns_resolve_thread(void *arg) {
    DnsAsyncState *st = (DnsAsyncState *)arg;
    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;
    struct addrinfo *r = NULL;
    int rc = getaddrinfo(st->host, st->port, &hints, &r);
    pthread_mutex_lock(&st->mu);
    if (st->abandoned) {
        pthread_mutex_unlock(&st->mu);
        if (r) freeaddrinfo(r);
        pthread_cond_destroy(&st->cv);
        pthread_mutex_destroy(&st->mu);
        free(st);
        dns_pool_release();
        return NULL;
    }
    st->res = r;
    st->gai_rc = rc;
    st->done = true;
    pthread_cond_signal(&st->cv);
    pthread_mutex_unlock(&st->mu);
    dns_pool_release();
    return NULL;
}

static int resolve_host_with_deadline(const char *host, const char *port,
                                      const SharedBudget *budget,
                                      struct addrinfo **out_res,
                                      bool *deadline_exceeded) {
    *out_res = NULL;
    struct in_addr a4; struct in6_addr a6;
    if (inet_pton(AF_INET, host, &a4) == 1 || inet_pton(AF_INET6, host, &a6) == 1) {
        struct addrinfo hints;
        memset(&hints, 0, sizeof(hints));
        hints.ai_family = AF_UNSPEC; hints.ai_socktype = SOCK_STREAM; hints.ai_flags = AI_NUMERICHOST;
        return (getaddrinfo(host, port, &hints, out_res) == 0 && *out_res) ? 0 : -1;
    }
    int64_t rem = budget_remaining_ms(budget);
    if (rem <= 0) { if (deadline_exceeded) *deadline_exceeded = true; return -3; }
    pthread_mutex_lock(&g_dns_pool_mu);
    if (g_dns_inflight >= DNS_MAX_INFLIGHT) {
        pthread_mutex_unlock(&g_dns_pool_mu);
        return -1;
    }
    g_dns_inflight++;
    pthread_mutex_unlock(&g_dns_pool_mu);
    DnsAsyncState *st = (DnsAsyncState *)calloc(1, sizeof(DnsAsyncState));
    if (!st) { dns_pool_release(); return -1; }
    snprintf(st->host, sizeof(st->host), "%s", host);
    snprintf(st->port, sizeof(st->port), "%s", port);
    pthread_mutex_init(&st->mu, NULL);
    pthread_condattr_t cattr;
    pthread_condattr_init(&cattr);
    pthread_condattr_setclock(&cattr, CLOCK_MONOTONIC);
    pthread_cond_init(&st->cv, &cattr);
    pthread_condattr_destroy(&cattr);

    pthread_attr_t tattr;
    pthread_attr_init(&tattr);
    pthread_attr_setdetachstate(&tattr, PTHREAD_CREATE_DETACHED);
    pthread_t th;
    if (pthread_create(&th, &tattr, dns_resolve_thread, st) != 0) {
        pthread_attr_destroy(&tattr);
        pthread_cond_destroy(&st->cv);
        pthread_mutex_destroy(&st->mu);
        free(st);
        dns_pool_release();
        return -1;
    }
    pthread_attr_destroy(&tattr);

    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    int64_t add_ns = (rem % 1000) * 1000000LL;
    ts.tv_sec += (time_t)(rem / 1000);
    ts.tv_nsec += (long)add_ns;
    if (ts.tv_nsec >= 1000000000L) { ts.tv_sec += 1; ts.tv_nsec -= 1000000000L; }

    pthread_mutex_lock(&st->mu);
    while (!st->done) {
        int wr = pthread_cond_timedwait(&st->cv, &st->mu, &ts);
        if (wr == ETIMEDOUT) break;
    }
    if (!st->done) {
        st->abandoned = true;
        pthread_mutex_unlock(&st->mu);
        if (deadline_exceeded) *deadline_exceeded = true;
        return -3;
    }
    int rc = (st->gai_rc == 0 && st->res) ? 0 : -1;
    *out_res = st->res;
    pthread_mutex_unlock(&st->mu);
    pthread_cond_destroy(&st->cv);
    pthread_mutex_destroy(&st->mu);
    free(st);
    return rc;
}

static bool fsync_parent_dir(const char *path) {
    const char *sl=strrchr(path,'/');char dir[512];
    if(sl){size_t n=(size_t)(sl-path);if(n>=sizeof(dir))return false;
        if(!n){dir[0]='/';dir[1]='\0';}else{memcpy(dir,path,n);dir[n]='\0';}}
    else snprintf(dir,sizeof(dir),".");
    int fd=open(dir,O_RDONLY|O_DIRECTORY);if(fd<0)return false;
    bool ok=fsync(fd)==0;if(close(fd)!=0)ok=false;return ok;
}
static int queue_lock_deadline(const char *path, const SharedBudget *budget, bool *deadline_exceeded) {
    if (deadline_exceeded) *deadline_exceeded = false;
    int fd = open(path, O_CREAT | O_RDWR, 0644);
    if (fd < 0) return -1;
    for (;;) {
        if (budget_deadline_expired(budget)) {
            close(fd); if (deadline_exceeded) *deadline_exceeded = true; return -3;
        }
        if (flock(fd, LOCK_EX | LOCK_NB) == 0) {
            if (!budget_deadline_expired(budget)) return fd;
            close(fd); if (deadline_exceeded) *deadline_exceeded = true; return -3;
        }
        if (errno == EINTR) continue;
        if (errno != EWOULDBLOCK) { close(fd); return -1; }
        if (budget && budget->has_max_rtt && budget_deadline_expired(budget)) {
            close(fd);
            if (deadline_exceeded) *deadline_exceeded = true;
            return -3;
        }
        struct timespec sl = {0, 1000000L};
        nanosleep(&sl, NULL);
    }
}

static inline int queue_lock(const char *path) {
    int fd=open(path,O_CREAT|O_RDWR,0644);if(fd<0)return -1;
    int rc;do{rc=flock(fd,LOCK_EX);}while(rc<0 && errno==EINTR);
    if(rc<0){close(fd);return -1;}return fd;
}

static int native_tcp_http_request(const char *method, const char *url, const char *query_params,
                                   const char *fields_csv, const char *if_none_match,
                                   const char *post_body, const char *idemp_key, bool is_delta,
                                   SharedBudget *budget,
                                   int *out_status, char *out_etag, size_t etag_sz,
                                   char *out_body, size_t body_sz,
                                   bool *budget_exceeded, bool *deadline_exceeded) {
    if (budget_exceeded) *budget_exceeded = false;
    if (deadline_exceeded) *deadline_exceeded = false;
    if (budget_deadline_expired(budget)) { if (deadline_exceeded) *deadline_exceeded = true; return -3; }

    char host[128], port[16], path[MAX_STR+1];
    if (!parse_http_url(url, host, sizeof(host), port, sizeof(port), path, sizeof(path))) return -1;

    char qs[MAX_STR*3+1] = {0}, full_path[MAX_STR*4+4] = {0};
    if (!build_query_string(query_params, qs, sizeof(qs))) return -1;
    int plen=snprintf(full_path,sizeof(full_path),"%s%s%s",path,qs[0]?(strchr(path,'?')?"&":"?"):"",qs);
    if(plen<0 || (size_t)plen>=sizeof(full_path))return -1;

    char req[2048]; int rlen = 0;
    if (strcmp(method, "POST") == 0) {
        size_t blen = post_body ? strlen(post_body) : 0;
        char url_hex[65], body_hex[65], ik_hex[65], ik_in[160];
        const char *use_ik = idemp_key;
        if (!use_ik || !use_ik[0]) {
            sha256_hex((const uint8_t *)url, strlen(url), url_hex);
            sha256_hex((const uint8_t *)(post_body ? post_body : ""), blen, body_hex);
            int ikl = snprintf(ik_in, sizeof(ik_in), "VAYU-POST-v2:%s:%s", url_hex, body_hex);
            if (ikl < 0 || (size_t)ikl >= sizeof(ik_in)) return -1;
            sha256_hex((const uint8_t *)ik_in, (size_t)ikl, ik_hex);
            use_ik = ik_hex;
        }
        rlen = snprintf(req, sizeof(req),
            "POST %s HTTP/1.1\r\nHost: %s:%s\r\nUser-Agent: VAYU/%s\r\n"
            "X-Vayu-Idempotency-Key: %.32s\r\n%s"
            "Content-Type: application/json\r\nContent-Length: %zu\r\nConnection: close\r\n\r\n%s",
            full_path, host, port, VAYU_VERSION, use_ik,
            is_delta ? "X-Vayu-Delta: true\r\n" : "", blen, post_body ? post_body : "");
    } else {
        rlen = snprintf(req, sizeof(req),
            "GET %s HTTP/1.1\r\nHost: %s:%s\r\nUser-Agent: VAYU/%s\r\n"
            "%s%s%s%s%s%sConnection: close\r\n\r\n",
            full_path, host, port, VAYU_VERSION,
            (fields_csv && fields_csv[0]) ? "X-Vayu-Fields: " : "",
            (fields_csv && fields_csv[0]) ? fields_csv : "",
            (fields_csv && fields_csv[0]) ? "\r\n" : "",
            (if_none_match && if_none_match[0]) ? "If-None-Match: " : "",
            (if_none_match && if_none_match[0]) ? if_none_match : "",
            (if_none_match && if_none_match[0]) ? "\r\n" : "");
    }
    if (rlen < 0 || (size_t)rlen >= sizeof(req)) return -1;

    /* R02/R03 PREVENTIVE CHECK: Reserve exact request bytes BEFORE opening socket! */
    if (!budget_reserve_bytes(budget, (int64_t)rlen)) {
        if (budget_exceeded) *budget_exceeded = true;
        return -2;
    }

    struct addrinfo *res = NULL;
    int drc = resolve_host_with_deadline(host, port, budget, &res, deadline_exceeded);
    if (drc != 0 || !res) {
        budget_refund_bytes(budget, (int64_t)rlen);
        return (drc == -3) ? -3 : -1;
    }

    int fd = -1;
    bool conn_dl = false;
    for (struct addrinfo *ai = res; ai != NULL; ai = ai->ai_next) {
        int64_t rem = budget_remaining_ms(budget);
        if (rem <= 0) { conn_dl = true; break; }
        int cand = socket(ai->ai_family, ai->ai_socktype, ai->ai_protocol);
        if (cand < 0) continue;
        int fl = fcntl(cand, F_GETFL, 0);
        if (fl >= 0) fcntl(cand, F_SETFL, fl | O_NONBLOCK);
        int cr = connect(cand, ai->ai_addr, ai->ai_addrlen);
        if (cr == 0) { fd = cand; break; }
        if (errno == EINPROGRESS) {
            struct pollfd pfd = { .fd = cand, .events = POLLOUT, .revents = 0 };
            int pr = poll(&pfd, 1, (int)(rem > INT_MAX ? INT_MAX : rem));
            if (pr == 0) { close(cand); conn_dl = true; break; }
            int so_err = 0; socklen_t slen = sizeof(so_err);
            if (pr > 0 && getsockopt(cand, SOL_SOCKET, SO_ERROR, &so_err, &slen) == 0 && so_err == 0) {
                fd = cand; break;
            }
        }
        close(cand);
    }
    freeaddrinfo(res);
    if (fd < 0) {
        budget_refund_bytes(budget, (int64_t)rlen);
        if (conn_dl) { if (deadline_exceeded) *deadline_exceeded = true; return -3; }
        return -1;
    }

    /* Account each successful send, refund only unsent reservation on failure. */
    size_t sent_tot = 0; int send_rc = 0;
    while (sent_tot < (size_t)rlen) {
        int64_t rem = budget_remaining_ms(budget);
        if (rem <= 0) { send_rc = -3; break; }
        struct pollfd pfd = { .fd = fd, .events = POLLOUT, .revents = 0 };
        int pr = poll(&pfd, 1, (int)(rem > INT_MAX ? INT_MAX : rem));
        if (pr == 0) { send_rc = -3; break; }
        if (pr < 0) { if (errno == EINTR) continue; send_rc = -1; break; }
        ssize_t n = send(fd, req + sent_tot, (size_t)rlen - sent_tot, 0);
        if (n < 0 && (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK)) continue;
        if (n <= 0) { send_rc = -1; break; }
        sent_tot += (size_t)n;
        budget_record_metric(budget, 1, (int64_t)n);
    }
    if (send_rc) {
        budget_refund_bytes(budget, (int64_t)((size_t)rlen - sent_tot));
        close(fd);
        if (send_rc == -3 && deadline_exceeded) *deadline_exceeded = true;
        return send_rc;
    }

    /* R02/R03 PREVENTIVE RECEIVE LOOP: NEVER recv() more bytes than remaining budget! */
    char resp[16384]; size_t total = 0;
    while (total + 1 < sizeof(resp)) {
        int64_t rem_ms = budget_remaining_ms(budget);
        if (rem_ms <= 0) { close(fd); if (deadline_exceeded) *deadline_exceeded = true; return -3; }
        struct pollfd pfd = { .fd = fd, .events = POLLIN, .revents = 0 };
        int pr = poll(&pfd, 1, (int)(rem_ms > INT_MAX ? INT_MAX : rem_ms));
        if (pr == 0) { close(fd); if (deadline_exceeded) *deadline_exceeded = true; return -3; }
        if (pr < 0) { close(fd); return -1; }

        int64_t buf_space = (int64_t)(sizeof(resp) - 1 - total);
        int64_t allowed = budget_reserve_upto(budget, buf_space);
        if (allowed == 0) {
            /* Check if server closed cleanly (EOF) or still has excess data via MSG_PEEK 1 byte */
            char peek_c = 0;
            ssize_t pk = recv(fd, &peek_c, 1, MSG_PEEK);
            if (pk == 0) break; /* Exact EOF right at budget boundary — OK! */
            close(fd);
            if (budget_exceeded) *budget_exceeded = true;
            return -2;
        }
        ssize_t n = recv(fd, resp + total, (size_t)allowed, 0);
        if (n < 0) {
            budget_refund_bytes(budget, allowed);
            if (errno == EAGAIN || errno == EWOULDBLOCK) continue;
            close(fd); return -1;
        }
        if (n == 0) {
            budget_refund_bytes(budget, allowed);
            break;
        }
        if ((int64_t)n < allowed) budget_refund_bytes(budget, allowed - (int64_t)n);
        total += (size_t)n;
        budget_record_metric(budget, 2, (int64_t)n);
    }
    resp[total] = '\0';
    close(fd);
    if (total == 0 || total == sizeof(resp) - 1 || memchr(resp, '\0', total)) return -1;

    /* R05 FIX: Strict HTTP response framing validation! */
    char *hdr_end = strstr(resp, "\r\n\r\n");
    if (!hdr_end) return -1; /* Incomplete headers! */

    int code = 0;
    if ((strncmp(resp,"HTTP/1.0 ",9)!=0 && strncmp(resp,"HTTP/1.1 ",9)!=0) ||
        !isdigit((unsigned char)resp[9]) || !isdigit((unsigned char)resp[10]) || !isdigit((unsigned char)resp[11]) || resp[12]!=' ' ||
        sscanf(resp, "HTTP/%*s %d", &code) != 1 || code < 100 || code > 599) return -1;
    if (out_status) *out_status = code;
    if (out_etag && etag_sz > 0) out_etag[0] = '\0';

    bool has_cl = false, is_chunked = false;
    long long declared_cl = -1;
    char *hline = strstr(resp, "\r\n");
    while (hline && hline < hdr_end) {
        hline += 2;
        if (hline >= hdr_end) break;
        char *eol = strstr(hline, "\r\n");
        if (!eol || eol > hdr_end) break;
        size_t llen = (size_t)(eol - hline);
        const char *sep=memchr(hline,':',llen);
        if(!sep || sep==hline)return -1;
        for(const char *c=hline;c<sep;c++)if(!isalnum((unsigned char)*c)&&!strchr("!#$%&'*+-.^_`|~",*c))return -1;
        for(const char *c=sep+1;c<eol;c++)if(((unsigned char)*c<32 && *c!='\t')||(unsigned char)*c==127)return -1;
        if (llen >= 15 && ci_strncasecmp(hline, "Content-Length:", 15) == 0) {
            char clbuf[32] = {0};
            const char *vp = hline + 15;
            while (vp < eol && (*vp == ' ' || *vp == '\t')) vp++;
            size_t vl = (size_t)(eol - vp);
            while (vl > 0 && (vp[vl - 1] == ' ' || vp[vl - 1] == '\t')) vl--;
            if (vl == 0 || vl >= sizeof(clbuf)) return -1;
            memcpy(clbuf, vp, vl); clbuf[vl] = '\0';
            for (size_t i = 0; i < vl; i++) if (!isdigit((unsigned char)clbuf[i])) return -1;
            errno = 0; char *end = NULL;
            long long v = strtoll(clbuf, &end, 10);
            if (errno == ERANGE || end != clbuf + vl || v < 0) return -1;
            if (has_cl && declared_cl != v) return -1; /* Conflicting duplicate Content-Length */
            has_cl = true; declared_cl = v;
        } else if (llen >= 18 && ci_strncasecmp(hline, "Transfer-Encoding:", 18) == 0) {
            char tebuf[64] = {0};
            const char *vp = hline + 18;
            while (vp < eol && (*vp == ' ' || *vp == '\t')) vp++;
            size_t vl = (size_t)(eol - vp);
            while (vl && (vp[vl-1] == ' ' || vp[vl-1] == '\t')) --vl;
            if (vl >= sizeof(tebuf) || is_chunked) return -1;
            memcpy(tebuf, vp, vl); tebuf[vl] = '\0';
            for (size_t i = 0; i < vl; i++) tebuf[i] = (char)tolower((unsigned char)tebuf[i]);
            if (strcmp(tebuf, "chunked") == 0) is_chunked = true;
            else return -1; /* Unsupported transfer encoding */
        } else if (out_etag && etag_sz > 0 && llen > 5 && ci_strncasecmp(hline, "ETag:", 5) == 0) {
            const char *vp = hline + 5;
            while (vp < eol && (*vp == ' ' || *vp == '\t')) vp++;
            size_t vl = (size_t)(eol - vp);
            if (vl >= etag_sz) return -1;
            memcpy(out_etag, vp, vl); out_etag[vl] = '\0';
        }
        hline = eol;
    }

    const char *raw_body = hdr_end + 4;
    size_t raw_body_len = total - (size_t)(raw_body - resp);
    if (has_cl && is_chunked) return -1;
    if (code == 204 || code == 304) {
        if (raw_body_len != 0) return -1;
        if (out_body && body_sz > 0) out_body[0] = '\0';
        return 0;
    }
    if (is_chunked) {
        if (out_body && body_sz > 0) {
            if (!decode_chunked_body(raw_body, raw_body_len, out_body, body_sz)) return -1;
        }
        return 0;
    }
    if (has_cl) {
        if ((long long)raw_body_len != declared_cl) return -1; /* R05: Reject truncated or oversized body! */
    }
    if (out_body && body_sz > 0) {
        if (raw_body_len >= body_sz) return -1;
        memcpy(out_body, raw_body, raw_body_len);
        out_body[raw_body_len] = '\0';
    }
    return 0;
}

/* R06, R07, S04/S05, S09 FIX: Strict MCP JSON-RPC 2.0 + isError=true rejection + deadline poll! */
static bool build_mcp_args_json(const char *params, char *out, size_t out_sz) {
    if (!params || !*params) return snprintf(out,out_sz,"{}") == 2 && out_sz >= 3;
    if (out_sz < 3) return false;
    char keys[32][128]; size_t count=0, pos=0;
    out[pos++]='{';
    const char *p=params;
    while (*p) {
        while (isspace((unsigned char)*p)) p++;
        const char *ks=p;
        if (!isalpha((unsigned char)*p) && *p!='_') return false;
        while (isalnum((unsigned char)*p) || *p=='_') p++;
        size_t kl=(size_t)(p-ks);
        if (kl>=sizeof(keys[0]) || count>=32) return false;
        char key[128]; memcpy(key,ks,kl); key[kl]='\0';
        for (size_t i=0;i<count;i++) if (!strcmp(key,keys[i])) return false;
        memcpy(keys[count],key,kl+1);
        while (isspace((unsigned char)*p)) p++;
        if (*p!='=') return false;
        p++; while (isspace((unsigned char)*p)) p++;
        char val[1024], ke[260], ve[2048];
        if (*p=='"') {
            JsonParser jp={.p=p,.ok=true,.err={0}};
            if (!jp_parse_string(&jp,val,sizeof(val)) || !json_escape_string(val,ve,sizeof(ve))) return false;
            p=jp.p; while (isspace((unsigned char)*p)) p++;
        } else {
            const char *start=p; while (*p && *p!=',') p++;
            size_t n=(size_t)(p-start); while (n && isspace((unsigned char)start[n-1])) n--;
            if (!n || n>=sizeof(val)) return false;
            memcpy(val,start,n);val[n]='\0';
            if (!strcmp(val,"true") || !strcmp(val,"false") || !strcmp(val,"null")) snprintf(ve,sizeof(ve),"%s",val);
            else if (val[0]=='-' || isdigit((unsigned char)val[0])) {
                char *end=NULL;errno=0;long long number=strtoll(val,&end,10);
                if (errno || end==val || *end) return false;
                snprintf(ve,sizeof(ve),"%lld",number);
            } else {
                if (strchr(val,'"') || !json_escape_string(val,ve,sizeof(ve))) return false;
            }
        }
        if (!json_escape_string(key,ke,sizeof(ke))) return false;
        int n=snprintf(out+pos,out_sz-pos,"%s%s:%s",count?",":"",ke,ve);
        if (n<0 || (size_t)n>=out_sz-pos || out_sz-pos-(size_t)n<2) return false;
        pos+=(size_t)n;count++;
        if (!*p) break;
        if (*p++!=',') return false;
        while (isspace((unsigned char)*p)) p++;
        if (!*p) return false;
    }
    if (!count) return false;
    out[pos++]='}';out[pos]='\0';return true;
}

static bool mcp_write_all(int fd, const char *buf, size_t len, SharedBudget *budget) {
    size_t sent = 0;
    while (sent < len) {
        ssize_t w = write(fd, buf + sent, len - sent);
        if (w < 0) { if (errno == EINTR) continue; return false; }
        if (w == 0) return false;
        sent += (size_t)w;
    }
    budget_record_metric(budget, 3, (int64_t)sent);
    return true;
}

static int mcp_read_line_deadline(int fd, char *out_buf, size_t out_sz, const SharedBudget *budget, bool *deadline_exceeded, size_t *out_len) {
    size_t total = 0;
    if (out_len) *out_len = 0;
    while (total + 1 < out_sz) {
        int64_t rem = budget_remaining_ms(budget);
        if (rem <= 0) { if (deadline_exceeded) *deadline_exceeded = true; return -3; }
        struct pollfd pfd = { .fd = fd, .events = POLLIN, .revents = 0 };
        int pr = poll(&pfd, 1, (int)(rem > INT_MAX ? INT_MAX : rem));
        if (pr == 0) { if (deadline_exceeded) *deadline_exceeded = true; return -3; }
        if (pr < 0) { if (errno == EINTR) continue; return -1; }
        char c = 0;
        ssize_t n = read(fd, &c, 1);
        if (n < 0) { if (errno == EINTR) continue; return -1; }
        if (n == 0) break;
        if (out_len) *out_len = total + 1;
        if (c == '\0') return -1;
        out_buf[total++] = c;
        if (c == '\n') break;
    }
    if (total == 0 || total + 1 >= out_sz || out_buf[total-1] != '\n') return -1;
    out_buf[total] = '\0';
    if (out_len) *out_len = total;
    return 0;
}

static bool mcp_is_jsonrpc_notification(const char *buf) {
    JsonParser jp = { .p = buf, .ok = true, .err = {0} };
    jp_ws(&jp);
    if (*jp.p != '{') return false;
    jp.p++; jp_ws(&jp);
    bool has_v2 = false, has_method = false, has_id = false, has_res_or_err = false, has_params = false;
    if (*jp.p != '}') {
        while (true) {
            char k[64] = {0};
            if (!jp_parse_string(&jp, k, sizeof(k))) return false;
            jp_ws(&jp); if (*jp.p != ':') return false; jp.p++; jp_ws(&jp);
            if (strcmp(k, "jsonrpc") == 0) {
                char ver[32] = {0};
                if (has_v2 || !jp_parse_string(&jp, ver, sizeof(ver)) || strcmp(ver, "2.0") != 0) return false;
                has_v2 = true;
            } else if (strcmp(k, "method") == 0) {
                char m[128] = {0};
                if (has_method || !jp_parse_string(&jp, m, sizeof(m)) ||
                    (strcmp(m, "notifications/message") != 0 && strcmp(m, "notifications/progress") != 0)) return false;
                has_method = true;
            } else if (strcmp(k, "params") == 0) {
                if (has_params || (*jp.p != '{' && *jp.p != '[')) return false;
                has_params = true;
                if (!jp_skip_value(&jp, 1)) return false;
            } else {
                if (strcmp(k, "id") == 0) has_id = true;
                if (strcmp(k, "result") == 0 || strcmp(k, "error") == 0) has_res_or_err = true;
                if (!jp_skip_value(&jp, 1)) return false;
            }
            jp_ws(&jp);
            if (*jp.p == ',') { jp.p++; continue; }
            if (*jp.p == '}') { jp.p++; break; }
            return false;
        }
    }
    jp_ws(&jp);
    return (*jp.p == '\0' && has_v2 && has_method && !has_id && !has_res_or_err);
}

static int mcp_read_response_skip_notifs(int fd, char *out_buf, size_t out_sz, SharedBudget *budget, bool *deadline_exceeded, size_t *out_len) {
    for (int skips = 0; skips <= 16; skips++) {
        size_t len = 0;
        int rc = mcp_read_line_deadline(fd, out_buf, out_sz, budget, deadline_exceeded, &len);
        budget_record_metric(budget, 3, (int64_t)len);
        if (rc != 0) return rc;
        if (!mcp_is_jsonrpc_notification(out_buf)) {
            if (out_len) *out_len = len;
            return 0;
        }
    }
    return -1;
}

static int mcp_validate_envelope(char *buf, size_t buf_sz, int64_t expected_id, bool require_proto_ver) {
    JsonParser jp = { .p = buf, .ok = true, .err = {0} };
    jp_ws(&jp);
    if (*jp.p != '{') return -1;
    jp.p++;
    bool has_jsonrpc_20 = false, has_id = false, has_result = false, has_error = false;
    const char *res_start = NULL, *res_end = NULL;
    jp_ws(&jp);
    if (*jp.p != '}') {
        while (true) {
            char k[64] = {0};
            if (!jp_parse_string(&jp, k, sizeof(k))) return -1;
            jp_ws(&jp);
            if (*jp.p != ':') return -1;
            jp.p++; jp_ws(&jp);
            const char *vs = jp.p;
            if (strcmp(k, "jsonrpc") == 0) {
                if (has_jsonrpc_20) return -1;
                char ver[32] = {0};
                if (!jp_parse_string(&jp, ver, sizeof(ver)) || strcmp(ver, "2.0") != 0) return -1;
                has_jsonrpc_20 = true;
            } else if (strcmp(k, "id") == 0) {
                if (has_id) return -1;
                int64_t idv = -1; bool frac = false, ovf = false;
                if (!jp_parse_number_strict_int(&jp, &idv, &frac, &ovf) || frac || ovf || idv != expected_id) return -1;
                has_id = true;
            } else {
                if (!jp_skip_value(&jp, 1)) return -1;
                const char *ve = jp.p;
                if (strcmp(k, "method") == 0 || strcmp(k,"params")==0) return -1;
                if (strcmp(k, "error") == 0) has_error = true;
                if (strcmp(k, "result") == 0) {
                    if (has_result || *vs != '{') return -1;
                    has_result = true; res_start = vs; res_end = ve;
                }
            }
            jp_ws(&jp);
            if (*jp.p == ',') { jp.p++; continue; }
            if (*jp.p == '}') { jp.p++; break; }
            return -1;
        }
    }
    jp_ws(&jp);
    if (*jp.p != '\0' || !has_jsonrpc_20 || !has_id || has_error || !has_result) return -1;
    size_t rsz = (size_t)(res_end - res_start);
    if (rsz >= buf_sz) return -1;
    memmove(buf, res_start, rsz);
    buf[rsz] = '\0';

    bool found_proto = false, found_tools = false, found_caps = false, found_error_flag = false, found_server = false;
    JsonParser rjp = { .p = buf, .ok = true, .err = {0} };
    jp_ws(&rjp);
    if (*rjp.p == '{') {
        rjp.p++; jp_ws(&rjp);
        if (*rjp.p != '}') {
            while (true) {
                char rk[64] = {0};
                if (!jp_parse_string(&rjp, rk, sizeof(rk))) return -1;
                jp_ws(&rjp);
                if (*rjp.p != ':') return -1;
                rjp.p++; jp_ws(&rjp);
                if (require_proto_ver && strcmp(rk, "protocolVersion") == 0) {
                    char pv[64] = {0};
                    if (found_proto || !jp_parse_string(&rjp, pv, sizeof(pv)) || strcmp(pv, "2024-11-05") != 0) return -1;
                    found_proto = true;
                } else if (require_proto_ver && strcmp(rk, "capabilities") == 0) {
                    if (found_caps || *rjp.p != '{') return -1;
                    found_caps = true; rjp.p++; jp_ws(&rjp);
                    while (*rjp.p != '}') {
                        char ck[64]; if (!jp_parse_string(&rjp, ck, sizeof(ck))) return -1;
                        jp_ws(&rjp); if (*rjp.p++ != ':') return -1; jp_ws(&rjp);
                        if (strcmp(ck,"tools")==0) { if (found_tools || *rjp.p!='{') return -1; found_tools=true; }
                        if (!jp_skip_value(&rjp,1)) return -1;
                        jp_ws(&rjp); if (*rjp.p=='}') break;
                        if (*rjp.p++!=',') return -1;
                    }
                    rjp.p++;
                } else if (require_proto_ver && strcmp(rk, "serverInfo") == 0) {
                    if (found_server || *rjp.p != '{') return -1;
                    found_server = true; rjp.p++; jp_ws(&rjp);
                    bool name_seen=false, version_seen=false;
                    while (*rjp.p != '}') {
                        char sk[64]; if (!jp_parse_string(&rjp, sk, sizeof(sk))) return -1;
                        jp_ws(&rjp); if (*rjp.p++ != ':') return -1; jp_ws(&rjp);
                        if (strcmp(sk, "name")==0 || strcmp(sk, "version")==0) {
                            bool *seen = strcmp(sk,"name")==0 ? &name_seen : &version_seen;
                            char value[256]; if (*seen || !jp_parse_string(&rjp,value,sizeof(value)) || !value[0]) return -1; *seen=true;
                        } else if (!jp_skip_value(&rjp,1)) return -1;
                        jp_ws(&rjp); if (*rjp.p=='}') break; if (*rjp.p++!=',') return -1;
                    }
                    if (!name_seen || !version_seen) return -1;
                    rjp.p++;
                } else {
                    if (!require_proto_ver && strcmp(rk, "isError") == 0) {
                        if (found_error_flag) return -1;
                        found_error_flag = true;
                        if (strncmp(rjp.p,"true",4)==0) return -4;
                        if (strncmp(rjp.p,"false",5)!=0) return -1;
                    }
                    if (!jp_skip_value(&rjp, 1)) return -1;
                }
                jp_ws(&rjp);
                if (*rjp.p == ',') { rjp.p++; continue; }
                if (*rjp.p == '}') { rjp.p++; break; }
                return -1;
            }
        }
    }
    if (require_proto_ver && (!found_proto || !found_caps || !found_tools || !found_server)) return -1;
    return 0;
}

static int mcp_unwrap_text_content(char *buf, size_t cap) {
    JsonParser jp={.p=buf,.ok=true}; jp_ws(&jp); if (*jp.p++!='{') return -1;
    jp_ws(&jp); bool seen=false; char text[8192]={0};
    while (*jp.p!='}') {
        char key[64]; if(!jp_parse_string(&jp,key,sizeof(key))) return -1;
        jp_ws(&jp); if(*jp.p++!=':') return -1; jp_ws(&jp);
        if(strcmp(key,"content")==0) {
            if(seen || *jp.p++!='[') return -1;
            seen=true; jp_ws(&jp); if(*jp.p++!='{') return -1; jp_ws(&jp);
            bool type=false, has_text=false;
            while(*jp.p!='}') {
                char k[64]; if(!jp_parse_string(&jp,k,sizeof(k))) return -1;
                jp_ws(&jp); if(*jp.p++!=':') return -1; jp_ws(&jp);
                if(strcmp(k,"type")==0) { char t[16]; if(type || !jp_parse_string(&jp,t,sizeof(t)) || strcmp(t,"text")) return -1; type=true; }
                else if(strcmp(k,"text")==0) { if(has_text || !jp_parse_string(&jp,text,sizeof(text))) return -1; has_text=true; }
                else if(!jp_skip_value(&jp,1)) return -1;
                jp_ws(&jp); if(*jp.p=='}') break; if(*jp.p++!=',') return -1;
            }
            jp.p++; jp_ws(&jp); if(!type || !has_text || *jp.p++!=']') return -1;
        } else if(!jp_skip_value(&jp,1)) return -1;
        jp_ws(&jp); if(*jp.p=='}') break; if(*jp.p++!=',') return -1;
    }
    if(!seen) return 0;
    JsonParser obj={.p=text,.ok=true}; jp_ws(&obj);
    if(*obj.p!='{' || !jp_skip_value(&obj,1)) return -1;
    jp_ws(&obj); if(*obj.p || strlen(text)>=cap) return -1;
    memcpy(buf,text,strlen(text)+1); return 0;
}

static int mcp_stdio_call(const char *bin_path, const char *tool, const char *args_json_or_str,
                          bool args_is_raw_json, bool use_handshake,
                          const char fields[MAX_FIELDS][MAX_IDENT], int field_count,
                          SharedBudget *budget, char *out_buf, size_t out_sz,
                          bool *budget_exceeded, bool *deadline_exceeded) {
    if (budget_exceeded) *budget_exceeded = false;
    if (deadline_exceeded) *deadline_exceeded = false;
    if (budget_deadline_expired(budget)) { if (deadline_exceeded) *deadline_exceeded = true; return -3; }

    char tool_esc[160], args_esc[1024], flist[256] = {0};
    if (!json_escape_string(tool, tool_esc, sizeof(tool_esc))) return -1;
    if (!args_is_raw_json) {
        if (!build_mcp_args_json(args_json_or_str, args_esc, sizeof(args_esc))) return -1;
    } else {
        int n=snprintf(args_esc, sizeof(args_esc), "%s", args_json_or_str ? args_json_or_str : "{}");
        if(n<0 || (size_t)n>=sizeof(args_esc))return -1;
        JsonParser jp={.p=args_esc,.ok=true};if(!jp_skip_value(&jp,1))return -1;jp_ws(&jp);if(*jp.p)return -1;
    }
    for (int i = 0; i < field_count; i++) {
        if (i > 0) strncat(flist, ",", sizeof(flist) - strlen(flist) - 1);
        strncat(flist, fields[i], sizeof(flist) - strlen(flist) - 1);
    }
    int64_t call_id = use_handshake ? 2 : 1;
    char req[1536];
    int rlen = snprintf(req, sizeof(req),
        "{\"jsonrpc\":\"2.0\",\"id\":%lld,\"method\":\"tools/call\",\"params\":{\"name\":%s,\"arguments\":%s,\"_vayu_fields\":\"%s\"}}\n",
        (long long)call_id, tool_esc, args_esc, flist);
    if (rlen <= 0 || (size_t)rlen >= sizeof(req)) return -1;

    int in_pipe[2], out_pipe[2];
    if (pipe(in_pipe) != 0) return -1;
    if (pipe(out_pipe) != 0) { close(in_pipe[0]); close(in_pipe[1]); return -1; }
    pid_t pid = fork();
    if (pid < 0) {
        close(in_pipe[0]); close(in_pipe[1]); close(out_pipe[0]); close(out_pipe[1]);
        return -1;
    }
    if (pid == 0) {
        dup2(in_pipe[0], STDIN_FILENO); dup2(out_pipe[1], STDOUT_FILENO);
        close(in_pipe[0]); close(in_pipe[1]); close(out_pipe[0]); close(out_pipe[1]);
        char *argv[] = { (char *)bin_path, NULL };
        execvp(bin_path, argv);
        _exit(127);
    }
    close(in_pipe[0]); close(out_pipe[1]);

    size_t total_read = 0;
    bool invalid_bytes = false;

    if (use_handshake) {
        /* Wave H (S09): Full MCP 2024-11-05 multi-turn initialize -> notifications/initialized -> tools/call */
        char init_req[512];
        int ilen = snprintf(init_req, sizeof(init_req),
            "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"protocolVersion\":\"2024-11-05\",\"capabilities\":{},\"clientInfo\":{\"name\":\"VAYU\",\"version\":\"%s\"}}}\n",
            VAYU_VERSION);
        const char *notif_req = "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}\n";
        char init_resp[2048]; size_t ir_len = 0;
        if (ilen <= 0 || !mcp_write_all(in_pipe[1], init_req, (size_t)ilen, budget)) {
            close(in_pipe[1]); close(out_pipe[0]); kill(pid, SIGKILL);
            while (waitpid(pid, NULL, 0) < 0 && errno == EINTR) {}
            return -1;
        }
        int r1 = mcp_read_response_skip_notifs(out_pipe[0], init_resp, sizeof(init_resp), budget, deadline_exceeded, &ir_len);
        if (r1 != 0 || mcp_validate_envelope(init_resp, sizeof(init_resp), 1, true) != 0) {
            close(in_pipe[1]); close(out_pipe[0]); kill(pid, SIGKILL);
            while (waitpid(pid, NULL, 0) < 0 && errno == EINTR) {}
            return (r1 == -3) ? -3 : -1;
        }
        if (!mcp_write_all(in_pipe[1], notif_req, strlen(notif_req), budget) ||
            !mcp_write_all(in_pipe[1], req, (size_t)rlen, budget)) {
            close(in_pipe[1]); close(out_pipe[0]); kill(pid, SIGKILL);
            while (waitpid(pid, NULL, 0) < 0 && errno == EINTR) {}
            return -1;
        }
        close(in_pipe[1]);
        int r2 = mcp_read_response_skip_notifs(out_pipe[0], out_buf, out_sz, budget, deadline_exceeded, &total_read);
        close(out_pipe[0]);
        if (r2 != 0) {
            kill(pid, SIGKILL);
            while (waitpid(pid, NULL, 0) < 0 && errno == EINTR) {}
            return (r2 == -3) ? -3 : -1;
        }
    } else {
        if (!mcp_write_all(in_pipe[1], req, (size_t)rlen, budget)) {
            close(in_pipe[1]); kill(pid, SIGKILL); close(out_pipe[0]);
            while (waitpid(pid, NULL, 0) < 0 && errno == EINTR) {}
            return -1;
        }
        close(in_pipe[1]);
        while (total_read + 1 < out_sz) {
            int64_t rem = budget_remaining_ms(budget);
            if (rem <= 0) {
                kill(pid, SIGKILL); close(out_pipe[0]); waitpid(pid, NULL, 0);
                if (deadline_exceeded) *deadline_exceeded = true;
                return -3;
            }
            struct pollfd pfd = { .fd = out_pipe[0], .events = POLLIN, .revents = 0 };
            int pr = poll(&pfd, 1, (int)(rem > INT_MAX ? INT_MAX : rem));
            if (pr == 0) {
                kill(pid, SIGKILL); close(out_pipe[0]); waitpid(pid, NULL, 0);
                if (deadline_exceeded) *deadline_exceeded = true;
                return -3;
            }
            if (pr < 0) break;
            ssize_t n = read(out_pipe[0], out_buf + total_read, out_sz - 1 - total_read);
            if (n <= 0) break;
            total_read += (size_t)n;
        }
        invalid_bytes = memchr(out_buf, '\0', total_read) != NULL || total_read + 1 >= out_sz;
        out_buf[total_read] = '\0';
        close(out_pipe[0]);
        budget_record_metric(budget, 3, (int64_t)total_read);
    }

    int status = 0;
    double exit_deadline = (budget && budget->has_max_rtt) ? budget->deadline_ms : now_ms() + 5000.0;
    for (;;) {
        pid_t waited = waitpid(pid, &status, WNOHANG);
        if (waited == pid) break;
        if (waited < 0 && errno != EINTR) return -1;
        if (now_ms() >= exit_deadline) {
            kill(pid, SIGKILL);
            while (waitpid(pid, NULL, 0) < 0 && errno == EINTR) {}
            if (deadline_exceeded) *deadline_exceeded = true;
            return -3;
        }
        struct timespec sl = {0, 1000000L};
        nanosleep(&sl, NULL);
    }
    if (invalid_bytes || !(WIFEXITED(status) && WEXITSTATUS(status) == 0 && total_read > 0)) return -1;
    int er = mcp_validate_envelope(out_buf, out_sz, call_id, false);
    return (er == 0 && use_handshake) ? mcp_unwrap_text_content(out_buf,out_sz) : er;
}

/* ============================================================================
 * 7. ATOMIC LENGTH-PREFIXED CACHE & CHECKPOINT (S12: EXPIRY ENFORCED ON BOTH!)
 * ============================================================================ */

static bool cache_header(FILE *f, int64_t *expiry, size_t *sizes, int count) {
    char line[128]; if (!fgets(line,sizeof(line),f)) return false;
    char *nl=strchr(line,'\n'); if (!nl) return false; *nl='\0';
    char *p=line,*e=NULL;errno=0;long long x=strtoll(p,&e,10);
    if (errno || e==p || *e!=' ' || x<0) return false;
    *expiry=(int64_t)x;p=e;
    for (int i=0;i<count;i++) {
        if (*p++!=' ' || !isdigit((unsigned char)*p)) return false;
        errno=0;unsigned long long n=strtoull(p,&e,10);
        if (errno || e==p || n>SIZE_MAX) return false;
        sizes[i]=(size_t)n;p=e;
    }
    return *p=='\0';
}
static bool cas_read_blob(const char *path, bool check_ttl, char *out_buf, size_t out_sz) {
    FILE *f=fopen(path,"rb"); if (!f) return false;
    int64_t exp;size_t len;
    bool ok=cache_header(f,&exp,&len,1) && (!check_ttl || wall_ms()<=exp) && len<out_sz;
    if (ok) ok=fread(out_buf,1,len,f)==len && !memchr(out_buf,0,len) && fgetc(f)==EOF && !ferror(f);
    if (ok) out_buf[len]='\0'; else if(out_sz) out_buf[0]='\0';
    fclose(f);return ok;
}

static bool cas_write_blob_atomic(const char *path, int64_t exp_ms, const char *data) {
    char tmp[560]; snprintf(tmp, sizeof(tmp), "%s.tmp.%d.%lu", path, (int)getpid(), (unsigned long)pthread_self());
    FILE *f = fopen(tmp, "wb");
    if (!f) return false;
    size_t blen = strlen(data);
    bool ok = (fprintf(f, "%lld %zu\n", (long long)exp_ms, blen) > 0) &&
              (fwrite(data, 1, blen, f) == blen) &&
              (fflush(f) == 0) && (fsync(fileno(f)) == 0);
    if (fclose(f) != 0) ok = false;
    if (!ok) { remove(tmp); return false; }
    if (rename(tmp, path) != 0) { remove(tmp); return false; }
    return fsync_parent_dir(path);
}

/* Endpoint state is only reusable after acknowledged delivery. */
static bool delta_state_path(char *out, size_t cap, const char *dir, const char *url) {
    char hex[65]; sha256_hex((const uint8_t *)url,strlen(url),hex);
    int n=snprintf(out,cap,"%s/sync_delta_v2_%s.vdelta",dir,hex);
    return n>0 && (size_t)n<cap;
}
static int queue_pending_url(const char *path,const char *url) {
    FILE *f=fopen(path,"rb"); if(!f)return errno==ENOENT?0:-1;
    char *line=NULL;size_t cap=0;ssize_t n;int found=0;size_t ul=strlen(url);
    while((n=getline(&line,&cap,f))>=0){
        if(memchr(line,0,(size_t)n))continue;
        const char *q=line;while(isspace((unsigned char)*q))q++;
        if(strlen(q)>36 && !strncmp(q,"OP:",3) && q[35]==' ')q+=36;
        if(!strncmp(q,"DELTA ",6))q+=6;
        if(!strncmp(q,url,ul) && q[ul]==' '){found=1;break;}
    }
    if(ferror(f)||(!found&&!feof(f)))found=-1;
    free(line);if(fclose(f)!=0)found=-1;return found;
}
static bool invalidate_delta_state(const char *path) {
    if(unlink(path)==0)return fsync_parent_dir(path);
    return errno==ENOENT;
}
static bool append_sync_record(const char *path,const char *key,const char *url,const char *body,bool delta,off_t *start) {
    FILE *f=fopen(path,"ab");
    bool ok=f && fseeko(f,0,SEEK_END)==0;
    if(ok){*start=ftello(f);ok=*start>=0;}
    if(ok)ok=fprintf(f,"OP:%s %s%s %s\n",key,delta?"DELTA ":"",url,body)>0 && fflush(f)==0 && fsync(fileno(f))==0;
    if(f && fclose(f)!=0)ok=false;
    return ok && fsync_parent_dir(path);
}
/* Under the exclusive lock, only our final appended record can be removed. */
static bool rollback_sync_record(const char *path,off_t start) {
    if(start==0)return unlink(path)==0 && fsync_parent_dir(path);
    int fd=open(path,O_WRONLY);if(fd<0)return false;
    bool ok=ftruncate(fd,start)==0 && fsync(fd)==0;
    if(close(fd)!=0)ok=false;
    return ok;
}

/* S12 FIX: Atomic unified ETag + Body cache in ONE single length-prefixed file! */
static bool cas_read_http_unified(const char *path, char *out_etag, size_t etag_sz, char *out_body, size_t body_sz) {
    FILE *f=fopen(path,"rb"); if (!f) return false;
    int64_t exp;size_t lens[2];
    bool ok=cache_header(f,&exp,lens,2) && wall_ms()<=exp && lens[0]<etag_sz && lens[1]<body_sz;
    if (ok) {
        size_t elen=lens[0],blen=lens[1];
        ok=fread(out_etag,1,elen,f)==elen && fread(out_body,1,blen,f)==blen &&
           !memchr(out_etag,0,elen) && !memchr(out_body,0,blen) && fgetc(f)==EOF && !ferror(f);
        if (ok) {
            out_etag[elen]='\0';out_body[blen]='\0';
            for(size_t i=0;i<elen;i++) if((unsigned char)out_etag[i]<32 || out_etag[i]==127) ok=false;
        }
    }
    fclose(f);
    if(!ok){if(etag_sz)out_etag[0]='\0';if(body_sz)out_body[0]='\0';}
    return ok;
}

static bool cas_write_http_unified(const char *path, int64_t exp_ms, const char *etag, const char *body) {
    char tmp[560]; snprintf(tmp, sizeof(tmp), "%s.tmp.%d.%lu", path, (int)getpid(), (unsigned long)pthread_self());
    FILE *f = fopen(tmp, "wb");
    if (!f) return false;
    size_t elen = etag ? strlen(etag) : 0, blen = body ? strlen(body) : 0;
    bool ok = (fprintf(f, "%lld %zu %zu\n", (long long)exp_ms, elen, blen) > 0) &&
              (elen == 0 || fwrite(etag, 1, elen, f) == elen) &&
              (blen == 0 || fwrite(body, 1, blen, f) == blen) &&
              (fflush(f) == 0) && (fsync(fileno(f)) == 0);
    if (fclose(f) != 0) ok = false;
    if (!ok) { remove(tmp); return false; }
    if (rename(tmp, path) != 0) { remove(tmp); return false; }
    return fsync_parent_dir(path);
}

/* ============================================================================
 * 8. RUNTIME EXPRESSION EVALUATOR HOOK (INTERPRETED OR TRUE NATIVE AOT!)
 * ============================================================================ */

#ifdef VAYU_AOT_COMPILED
static bool aot_eval_step(int step_idx, const ValEnv *env, Value *out, char *err_buf, size_t err_sz);
static bool aot_eval_verify(int step_idx, const ValEnv *env, Value *out, char *err_buf, size_t err_sz);
static bool aot_eval_invar(int inv_idx, const ValEnv *env, Value *out, char *err_buf, size_t err_sz);
#else
static bool eval_expr(const char *expr, const ValEnv *env, bool dry_check, Value *out, char *err_buf, size_t err_sz);
#endif

/* ============================================================================
 * 9. HARDENED RUNTIME (R01-R07, R12-R16, S02, S07, S10-S14, S19, S26, S28)
 * ============================================================================ */

typedef struct {
    const FlowAST *ast;
    SharedBudget *budget;
    int step_idx;
    const char *cache_dir;
    const char *ckpt_dir;
    bool live_http, cache_hit, ckpt_hit, etag_304_hit, failed;
    int fail_code;
    int attempts;
    char raw_json[8192];
    char err_msg[160];
} WorkerTask;

static bool valid_step_payload(const StepDecl *st,const char *json) {
    JsonProp props[MAX_FIELDS];int n=0;char err[128];
    if(!json_parse_top_object(json,st->fields,st->field_count,props,&n,NULL,err,sizeof(err)))return false;
    for(int f=0;f<st->field_count;f++){bool found=false;for(int i=0;i<n;i++)if(strcmp(st->fields[f],props[i].key)==0)found=true;if(!found)return false;}
    return true;
}
static void *step_worker(void *arg) {
    WorkerTask *t = (WorkerTask *)arg;
    const StepDecl *st = &t->ast->steps[t->step_idx];
    const SourceDecl *src = (st->kind == STEP_FETCH) ? find_source(t->ast, st->source) : NULL;
    const McpDecl *md = (st->kind == STEP_MCP_CALL) ? find_mcp(t->ast, st->source) : NULL;

    /* R16 FIX: Strict simulation vs live consistency across BOTH HTTP and MCP! */
    const char *ns = t->live_http ? "live" : "sim";
    char key[2304];
    snprintf(key, sizeof(key), "%s|%s|%s|%s|", ns, src ? src->url : (md ? md->command : st->source), st->tool, st->params);
    for (int f = 0; f < st->field_count; f++) {
        strncat(key, st->fields[f], sizeof(key) - strlen(key) - 1);
        strncat(key, ",", sizeof(key) - strlen(key) - 1);
    }
    uint64_t h = fnv1a_64(key);

    char ckpath[512] = {0}, cpath[512] = {0};
    if (t->ckpt_dir && st->kind == STEP_FETCH) {
        snprintf(ckpath, sizeof(ckpath), "%s/%s_chk_%016llx.vchk", t->ckpt_dir, ns, (unsigned long long)h);
        /* S12 FIX: Enforce expiry on checkpoint reads too! */
        if (cas_read_blob(ckpath, true, t->raw_json, sizeof(t->raw_json)) && valid_step_payload(st,t->raw_json)) {
            t->ckpt_hit = true; return NULL;
        }
    }
    if (t->cache_dir && st->cache_ttl_ms > 0) {
        snprintf(cpath, sizeof(cpath), "%s/%s_cas_%016llx.cas", t->cache_dir, ns, (unsigned long long)h);
        if (cas_read_blob(cpath, true, t->raw_json, sizeof(t->raw_json)) && valid_step_payload(st,t->raw_json)) {
            t->cache_hit = true; return NULL;
        }
    }

    if (!t->live_http) {
        /* R16 FIX: Simulation mode NEVER executes real MCP binaries or network sockets! */
        if (!budget_reserve_call(t->budget)) {
            t->failed = true; t->fail_code = 9;
            snprintf(t->err_msg, sizeof(t->err_msg), "Global call budget exceeded in simulation");
            return NULL;
        }
        int64_t est = 64LL + (int64_t)st->field_count * 24LL;
        if (!budget_reserve_bytes(t->budget, est)) {
            t->failed = true; t->fail_code = 10;
            snprintf(t->err_msg, sizeof(t->err_msg), "Wire budget exceeded in simulation");
            return NULL;
        }
        budget_record_metric(t->budget, 4, est);
        t->attempts = 1;
        snprintf(t->raw_json, sizeof(t->raw_json), "{\"order_id\":\"ORD-9042\",\"amount\":18500,\"in_stock\":42,\"stock\":42}");
    } else if (st->kind == STEP_MCP_CALL) {
        if (!budget_reserve_call(t->budget)) {
            t->failed = true; t->fail_code = 9;
            snprintf(t->err_msg, sizeof(t->err_msg), "Global call budget exceeded before MCP '%s.%s'", st->source, st->tool);
            return NULL;
        }
        bool b_exc = false, d_exc = false;
        bool hs = (md && strcmp(md->transport, "mcp_stdio") == 0);
        int mrc = (!md || (!hs && strcmp(md->transport, "stdio") != 0)) ? -1 :
                  mcp_stdio_call(md->command, st->tool, st->params, false, hs, st->fields, st->field_count,
                                 t->budget, t->raw_json, sizeof(t->raw_json), &b_exc, &d_exc);
        t->attempts = 1;
        if (d_exc) { t->failed = true; t->fail_code = 16; snprintf(t->err_msg, sizeof(t->err_msg), "RTT deadline exceeded on MCP"); return NULL; }
        if (b_exc) { t->failed = true; t->fail_code = 10; snprintf(t->err_msg, sizeof(t->err_msg), "Byte budget exceeded on MCP"); return NULL; }
        if (mrc != 0) {
            t->failed = true; t->fail_code = 15;
            snprintf(t->err_msg, sizeof(t->err_msg), mrc == -4 ? "MCP tool returned isError=true on '%s.%s'" : "MCP protocol/call error on '%s.%s'", st->source, st->tool);
            return NULL;
        }
    } else {
        char ucache_path[512] = {0}, saved_etag[128] = {0}, saved_body[8192] = {0}, new_etag[128] = {0}, fcsv[MAX_FIELDS * MAX_IDENT] = {0};
        bool has_ucache = false;
        for (int f = 0; f < st->field_count; f++) {
            if (f > 0) strncat(fcsv, ",", sizeof(fcsv) - strlen(fcsv) - 1);
            strncat(fcsv, st->fields[f], sizeof(fcsv) - strlen(fcsv) - 1);
        }
        if (t->cache_dir) {
            snprintf(ucache_path, sizeof(ucache_path), "%s/live_http_%016llx.vcache", t->cache_dir, (unsigned long long)h);
            has_ucache = cas_read_http_unified(ucache_path, saved_etag, sizeof(saved_etag), saved_body, sizeof(saved_body));
            if(has_ucache&&!valid_step_payload(st,saved_body)){has_ucache=false;saved_etag[0]='\0';saved_body[0]='\0';}
        }

        int max_att = st->retry_count > 0 ? st->retry_count : 1;
        bool ok = false;
        for (int att = 1; att <= max_att; att++) {
            if (budget_deadline_expired(t->budget)) {
                t->failed = true; t->fail_code = 16;
                snprintf(t->err_msg, sizeof(t->err_msg), "Absolute RTT deadline exceeded before attempt %d", att);
                return NULL;
            }
            /* R01 FIX: Every attempt (including retries!) consumes from the global call budget! */
            if (!budget_reserve_call(t->budget)) {
                t->failed = true; t->fail_code = 9;
                snprintf(t->err_msg, sizeof(t->err_msg), "Global max_calls budget exceeded before attempt %d", att);
                return NULL;
            }
            t->attempts = att;
            int status = 0; bool b_exc = false, d_exc = false;
            int hrc = native_tcp_http_request("GET", src->url, st->params, fcsv, saved_etag, NULL, NULL, false, t->budget,
                                              &status, new_etag, sizeof(new_etag),
                                              t->raw_json, sizeof(t->raw_json), &b_exc, &d_exc);
            if (b_exc) { t->failed = true; t->fail_code = 10; snprintf(t->err_msg, sizeof(t->err_msg), "Preventive byte budget exceeded"); return NULL; }
            if (d_exc) { t->failed = true; t->fail_code = 16; snprintf(t->err_msg, sizeof(t->err_msg), "Absolute RTT deadline exceeded"); return NULL; }
            if (hrc == 0 && status == 304) {
                t->etag_304_hit = true;
                if (!has_ucache || !saved_etag[0] || !saved_body[0]) {
                    t->failed = true; t->fail_code = 15; snprintf(t->err_msg, sizeof(t->err_msg), "HTTP 304 without unified cached body"); return NULL;
                }
                snprintf(t->raw_json, sizeof(t->raw_json), "%s", saved_body);
                ok = true; break;
            }
            if (hrc == 0 && status >= 200 && status < 300) {
                if (ucache_path[0] && valid_step_payload(st,t->raw_json)) cas_write_http_unified(ucache_path, wall_ms() + 86400000LL, new_etag, t->raw_json);
                ok = true; break;
            }
            if (att < max_att) {
                int64_t rem = budget_remaining_ms(t->budget);
                if (rem <= 0) { t->failed = true; t->fail_code = 16; snprintf(t->err_msg, sizeof(t->err_msg), "Absolute RTT deadline exceeded before retry"); return NULL; }
                int64_t wait_ms = (rem < 10) ? rem : 10;
                struct timespec sl = { 0, (long)(wait_ms * 1000000L) };
                nanosleep(&sl, NULL);
            }
        }
        if (!ok) {
            t->failed = true; t->fail_code = 15;
            snprintf(t->err_msg, sizeof(t->err_msg), "HTTP fetch failed after %d attempt(s) on '%s'", t->attempts, st->source);
            return NULL;
        }
    }

    if ((cpath[0] || ckpath[0]) && !valid_step_payload(st,t->raw_json)) return NULL;
    if (cpath[0] && st->cache_ttl_ms > 0) {
        int64_t expiry;
        if (!chk_add(wall_ms(), st->cache_ttl_ms, &expiry)) {
            t->failed = true; t->fail_code = 4; snprintf(t->err_msg, sizeof(t->err_msg), "Cache expiry out of range"); return NULL;
        }
        cas_write_blob_atomic(cpath, expiry, t->raw_json);
    }
    if (ckpath[0]) cas_write_blob_atomic(ckpath, wall_ms() + 86400000LL, t->raw_json);
    return NULL;
}

static bool populate_env_strict(ValEnv *env, const StepDecl *st, const char *json, char *err_buf, size_t err_sz) {
    JsonProp props[MAX_FIELDS]; int pcnt = 0; bool has_err = false;
    if (!json_parse_top_object(json, st->fields, st->field_count, props, &pcnt, &has_err, err_buf, err_sz)) {
        return false;
    }
    for (int f = 0; f < st->field_count; f++) {
        bool found = false;
        for (int p = 0; p < pcnt; p++) {
            if (strcmp(props[p].key, st->fields[f]) == 0) {
                char key[128]; snprintf(key, sizeof(key), "%s.%s", st->var, st->fields[f]);
                if (!env_set(env, key, props[p].val)) { snprintf(err_buf, err_sz, "Env capacity exceeded"); return false; }
                found = true; break;
            }
        }
        if (!found) { snprintf(err_buf, err_sz, "Missing projected JSON field '%s'", st->fields[f]); return false; }
    }
    return true;
}

/* S10 FIX: Serialize evaluated value(s) of a step variable into a typed JSON payload for pipe */
static bool serialize_step_payload_json(const FlowAST *ast, const ValEnv *env, const char *var, char *out, size_t out_sz) {
    const Value *direct = env_get(env, var);
    if (direct) return format_value_json(direct, out, out_sz);
    for (int i = 0; i < ast->step_count; i++) {
        if (strcmp(ast->steps[i].var, var) == 0 && ast->steps[i].field_count > 0) {
            size_t pos = 0;
            if (pos + 2 >= out_sz) return false;
            out[pos++] = '{';
            for (int f = 0; f < ast->steps[i].field_count; f++) {
                char fk[128]; snprintf(fk, sizeof(fk), "%s.%s", var, ast->steps[i].fields[f]);
                const Value *fv = env_get(env, fk);
                char k_esc[128], v_esc[MAX_VAL_STR + 64];
                if (!json_escape_string(ast->steps[i].fields[f], k_esc, sizeof(k_esc))) return false;
                if (!format_value_json(fv, v_esc, sizeof(v_esc))) return false;
                int w = snprintf(out + pos, out_sz - pos, "%s%s:%s", f ? "," : "", k_esc, v_esc);
                if (w < 0 || pos + (size_t)w + 2 >= out_sz) return false;
                pos += (size_t)w;
            }
            out[pos++] = '}'; out[pos] = '\0';
            return true;
        }
    }
    return false;
}

static int run_native_flow(const FlowAST *ast, const StaticReport *rep,
                           const char *cache_dir, const char *ckpt_dir,
                           const char *receipt_path, bool fail_before_pipe, bool live_http) {
    double t0 = now_ms();
    if (cache_dir) mkdir(cache_dir, 0755);
    if (ckpt_dir)  mkdir(ckpt_dir, 0755);

    SharedBudget budget;
    budget_init(&budget, &ast->budget, t0);

    pthread_t threads[MAX_STEPS];
    WorkerTask tasks[MAX_STEPS];
    int tcount = 0;

    for (int i = 0; i < ast->step_count; i++) {
        if ((ast->steps[i].kind == STEP_FETCH || ast->steps[i].kind == STEP_MCP_CALL) && ast->steps[i].coalesced_with == -1) {
            memset(&tasks[tcount], 0, sizeof(WorkerTask));
            tasks[tcount].ast = ast;
            tasks[tcount].budget = &budget;
            tasks[tcount].step_idx = i;
            tasks[tcount].cache_dir = cache_dir;
            tasks[tcount].ckpt_dir = ckpt_dir;
            tasks[tcount].live_http = live_http;
            if (pthread_create(&threads[tcount], NULL, step_worker, &tasks[tcount]) != 0) {
                /* S02 FIX: Join all previously started threads before returning error! */
                for (int j = 0; j < tcount; j++) pthread_join(threads[j], NULL);
                budget_destroy(&budget);
                fprintf(stderr, "[VAYU-E015] Thread creation failed\n");
                return 15;
            }
            tcount++;
        }
    }

    ValEnv env; memset(&env, 0, sizeof(env));
    int cache_hits = 0, ckpt_hits = 0, etag_304_hits = 0, offline_queued = 0, delta_skipped = 0;
    int first_err = 0;
    char first_err_msg[160] = {0};

    for (int i = 0; i < tcount; i++) {
        pthread_join(threads[i], NULL);
        if (tasks[i].failed && first_err == 0) {
            first_err = tasks[i].fail_code ? tasks[i].fail_code : 15;
            snprintf(first_err_msg, sizeof(first_err_msg), "%s", tasks[i].err_msg);
        }
    }
    if (first_err != 0) {
        budget_destroy(&budget);
        fprintf(stderr, "[VAYU-E%03d] %s\n", first_err, first_err_msg);
        return first_err;
    }

    for (int i = 0; i < tcount; i++) {
        if (tasks[i].cache_hit) cache_hits++;
        if (tasks[i].ckpt_hit) ckpt_hits++;
        if (tasks[i].etag_304_hit) etag_304_hits++;
        const StepDecl *primary = &ast->steps[tasks[i].step_idx];
        char jerr[128] = {0};
        if (!populate_env_strict(&env, primary, tasks[i].raw_json, jerr, sizeof(jerr))) {
            budget_destroy(&budget);
            fprintf(stderr, "[VAYU-E004] JSON parse error on '%s': %s\n", primary->var, jerr);
            return 4;
        }
        for (int s = 0; s < ast->step_count; s++) {
            if (ast->steps[s].coalesced_with == tasks[i].step_idx) {
                if (!populate_env_strict(&env, &ast->steps[s], tasks[i].raw_json, jerr, sizeof(jerr))) {
                    budget_destroy(&budget); return 4;
                }
            }
        }
    }

    int tier_local_hits = 0, tier_cloud_escalations = 0;
    for (int i = 0; i < ast->step_count; i++) {
        const StepDecl *st = &ast->steps[i];
        if (st->kind == STEP_COMPUTE) {
            Value val; char ebuf[128] = {0};
#ifdef VAYU_AOT_COMPILED
            bool ok = aot_eval_step(i, &env, &val, ebuf, sizeof(ebuf));
#else
            bool ok = eval_expr(st->expr, &env, false, &val, ebuf, sizeof(ebuf));
#endif
            if (!ok) {
                budget_destroy(&budget);
                fprintf(stderr, "[VAYU-E004] Line %d: Compute error: %s\n", st->line, ebuf);
                return 4;
            }
            if (st->type_annot[0]) {
                bool tok = (strcmp(st->type_annot, "int") == 0 && val.kind == VAL_INT) ||
                           (strcmp(st->type_annot, "bool") == 0 && val.kind == VAL_BOOL) ||
                           (strcmp(st->type_annot, "str") == 0 && val.kind == VAL_STR);
                if (!tok) { budget_destroy(&budget); fprintf(stderr, "[VAYU-E004] Line %d: Type mismatch on '%s'\n", st->line, st->var); return 4; }
            }
            if (!env_set(&env, st->var, val)) { budget_destroy(&budget); fprintf(stderr, "[VAYU-E004] Env capacity exceeded\n"); return 4; }
            if (st->has_verify) {
                Value vr;
#ifdef VAYU_AOT_COMPILED
                bool vok = aot_eval_verify(i, &env, &vr, ebuf, sizeof(ebuf));
#else
                bool vok = eval_expr(st->verify_expr, &env, false, &vr, ebuf, sizeof(ebuf));
#endif
                if (!vok || (vr.kind == VAL_BOOL ? !vr.b_val : vr.i_val == 0)) {
                    budget_destroy(&budget);
                    fprintf(stderr, "[VAYU-E012] Verify Failed on '%s': %s\n", st->var, st->verify_expr);
                    return 12;
                }
            }
        } else if (st->kind == STEP_REASON) {
            int local_conf = st->reason_local_conf;
            if (live_http && st->source[0] && local_conf < st->tier_conf_threshold) {
                /* Wave H (S19): Real live HTTP AI/LLM endpoint escalation respecting SharedBudget! */
                if (!budget_reserve_call(&budget)) { budget_destroy(&budget); fprintf(stderr, "[VAYU-E009] Global call budget exceeded on reason\n"); return 9; }
                const SourceDecl *rsrc = find_source(ast, st->source);
                Value pval; char ebuf[128] = {0};
#ifdef VAYU_AOT_COMPILED
                bool pok = aot_eval_step(i, &env, &pval, ebuf, sizeof(ebuf));
#else
                bool pok = eval_expr(st->expr, &env, false, &pval, ebuf, sizeof(ebuf));
#endif
                if (!pok) { budget_destroy(&budget); fprintf(stderr, "[VAYU-E004] Line %d: Reason prompt error: %s\n", st->line, ebuf); return 4; }
                char pjson[MAX_VAL_STR * 2 + 16];
                if (!format_value_json(&pval, pjson, sizeof(pjson))) { budget_destroy(&budget); return 4; }
                char req_body[MAX_VAL_STR * 2 + 256];
                int rbl = snprintf(req_body, sizeof(req_body), "{\"flow\":\"%s\",\"step\":\"%s\",\"prompt\":%s}", ast->name, st->var, pjson);
                if (rbl <= 0 || (size_t)rbl >= sizeof(req_body)) { budget_destroy(&budget); return 4; }
                char resp_body[4096] = {0}; int st_code = 0; bool b_exc = false, d_exc = false;
                int hrc = rsrc ? native_tcp_http_request("POST", rsrc->url, NULL, NULL, NULL, req_body, NULL, false, &budget,
                                                         &st_code, NULL, 0, resp_body, sizeof(resp_body), &b_exc, &d_exc) : -1;
                if (b_exc) { budget_destroy(&budget); fprintf(stderr, "[VAYU-E010] Wire budget exceeded on reason\n"); return 10; }
                if (d_exc) { budget_destroy(&budget); fprintf(stderr, "[VAYU-E016] RTT deadline exceeded on reason\n"); return 16; }
                if (hrc != 0 || st_code < 200 || st_code >= 300) { budget_destroy(&budget); fprintf(stderr, "[VAYU-E015] Reason endpoint HTTP %d failed\n", st_code); return 15; }
                const char wf[MAX_FIELDS][MAX_IDENT] = {"answer"};
                JsonProp props[MAX_FIELDS]; int pcnt = 0; char jerr[128] = {0};
                if (!json_parse_top_object(resp_body, wf, 1, props, &pcnt, NULL, jerr, sizeof(jerr)) || pcnt != 1) {
                    budget_destroy(&budget); fprintf(stderr, "[VAYU-E004] Invalid reason endpoint JSON (expected scalar 'answer'): %s\n", jerr); return 4;
                }
                tier_cloud_escalations++;
                if (!env_set(&env, st->var, props[0].val)) { budget_destroy(&budget); return 4; }
            } else {
                if (local_conf >= st->tier_conf_threshold) tier_local_hits++;
                else { tier_cloud_escalations++; budget_record_metric(&budget, 4, 180); }
                Value v = { .kind = VAL_INT, .i_val = local_conf, .b_val = false, .s_val = {0} };
                if (!env_set(&env, st->var, v)) { budget_destroy(&budget); return 4; }
            }
        }
    }

    for (int i = 0; i < ast->invariant_count; i++) {
        Value ir; char ebuf[128] = {0};
#ifdef VAYU_AOT_COMPILED
        bool iok = aot_eval_invar(i, &env, &ir, ebuf, sizeof(ebuf));
#else
        bool iok = eval_expr(ast->invariants[i].expr, &env, false, &ir, ebuf, sizeof(ebuf));
#endif
        if (!iok || (ir.kind == VAL_BOOL ? !ir.b_val : ir.i_val == 0)) {
            budget_destroy(&budget);
            fprintf(stderr, "[VAYU-E012] Invariant '%s' FAILED: %s\n", ast->invariants[i].name, ast->invariants[i].expr);
            return 12;
        }
    }

    if (fail_before_pipe) { budget_destroy(&budget); fprintf(stderr, "[VAYU-SIM-CRASH] Simulated crash\n"); return 99; }

    /* Execute pipes (R01, R16, S10 FIXED!) */
    int pipes_executed = 0;
    for (int i = 0; i < ast->pipe_count; i++) {
        if (!budget_reserve_call(&budget)) { budget_destroy(&budget); fprintf(stderr, "[VAYU-E009] Global call budget exceeded on pipe\n"); return 9; }
        char payload_json[2048];
        if (!serialize_step_payload_json(ast, &env, ast->pipes[i].from_var, payload_json, sizeof(payload_json))) {
            budget_destroy(&budget); fprintf(stderr, "[VAYU-E004] Failed to serialize pipe payload '%s'\n", ast->pipes[i].from_var); return 4;
        }
        if (live_http) {
            const McpDecl *md = find_mcp(ast, ast->pipes[i].target_mcp);
            char resp[1024] = {0}; const char ef[MAX_FIELDS][MAX_IDENT] = {{0}};
            bool b_exc = false, d_exc = false;
            bool hs = (md && strcmp(md->transport, "mcp_stdio") == 0);
            int mrc = (!md || (!hs && strcmp(md->transport, "stdio") != 0)) ? -1 :
                      mcp_stdio_call(md->command, ast->pipes[i].target_tool, payload_json, true, hs, ef, 0, &budget, resp, sizeof(resp), &b_exc, &d_exc);
            if (d_exc) { budget_destroy(&budget); fprintf(stderr, "[VAYU-E016] RTT deadline exceeded on pipe\n"); return 16; }
            if (b_exc) { budget_destroy(&budget); fprintf(stderr, "[VAYU-E010] Byte budget exceeded on pipe\n"); return 10; }
            if (mrc != 0) { budget_destroy(&budget); fprintf(stderr, "[VAYU-E015] Pipe failed\n"); return 15; }
        } else {
            budget_record_metric(&budget, 4, (int64_t)strlen(payload_json));
        }
        pipes_executed++;
    }

    /* Execute syncs (Section 12-A/B/E: real @delta, stable per-op idempotency key, deadline-bounded queue lock!) */
    for (int i = 0; i < ast->sync_count; i++) {
        char val_s[MAX_VAL_STR + 128];
        if (!serialize_step_payload_json(ast,&env,ast->syncs[i].payload_var,val_s,sizeof(val_s))) { budget_destroy(&budget); return 4; }
        char body[MAX_VAL_STR + 256];
        int bl = snprintf(body, sizeof(body), "{\"%s\":%s}", ast->syncs[i].payload_var, val_s);
        if (bl <= 0 || (size_t)bl >= sizeof(body)) { budget_destroy(&budget); return 4; }

        const SourceDecl *tsrc = find_source(ast, ast->syncs[i].target_source);
        if (live_http) {
            if(!tsrc){budget_destroy(&budget);return 15;}
            char dpath[512]={0},qpath[512],lpath[512]; int lfd=-1,pending=0;
            if(cache_dir){
                int qn=snprintf(qpath,sizeof(qpath),"%s/offline_queue.log",cache_dir);
                int ln=snprintf(lpath,sizeof(lpath),"%s/offline_queue.lock",cache_dir);
                if(qn<0||(size_t)qn>=sizeof(qpath)||ln<0||(size_t)ln>=sizeof(lpath)||!delta_state_path(dpath,sizeof(dpath),cache_dir,tsrc->url)){budget_destroy(&budget);return 15;}
                bool lk_dl=false;lfd=queue_lock_deadline(lpath,&budget,&lk_dl);
                if(lfd<0){budget_destroy(&budget);fprintf(stderr,"[VAYU-E%03d] Offline queue lock failure or deadline\n",lk_dl?16:15);return lk_dl?16:15;}
                pending=queue_pending_url(qpath,tsrc->url);
                if(pending<0){close(lfd);budget_destroy(&budget);return 15;}
                char prev_body[MAX_VAL_STR+256];
                if(!pending && ast->syncs[i].delta_only && cas_read_blob(dpath,false,prev_body,sizeof(prev_body)) && !strcmp(prev_body,body)){
                    close(lfd);delta_skipped++;continue;
                }
                if(!invalidate_delta_state(dpath)){close(lfd);budget_destroy(&budget);return 15;}
            }
            /* Stable per-operation identity, including retries from the queue. */
            char op_hex[65],op_key[33]; unsigned char entropy[32];
            FILE *rng=fopen("/dev/urandom","rb");bool entropy_ok=rng && fread(entropy,1,sizeof(entropy),rng)==sizeof(entropy);
            if(rng && fclose(rng)!=0)entropy_ok=false;
            if(!entropy_ok){if(lfd>=0)close(lfd);budget_destroy(&budget);return 15;}
            sha256_hex(entropy,sizeof(entropy),op_hex);memcpy(op_key,op_hex,32);op_key[32]='\0';
            char rbody[512]; int st_code=0,hrc=-1;bool b_exc=false,d_exc=false;
            if(!pending && !budget_reserve_call(&budget)){if(lfd>=0)close(lfd);budget_destroy(&budget);fprintf(stderr,"[VAYU-E009] Global call budget exceeded on sync\n");return 9;}
            /* Write the operation identity before the first external attempt. */
            off_t start=-1;
            if(lfd>=0 && !append_sync_record(qpath,op_key,tsrc->url,body,ast->syncs[i].delta_only,&start)){
                close(lfd);budget_destroy(&budget);fprintf(stderr,"[VAYU-E015] Failed to durably write offline queue\n");return 15;
            }
            int64_t before_send=budget.http_req_bytes;
            if(!pending)hrc=native_tcp_http_request("POST",tsrc->url,NULL,NULL,NULL,body,op_key,ast->syncs[i].delta_only,&budget,&st_code,NULL,0,rbody,sizeof(rbody),&b_exc,&d_exc);
            if(b_exc||d_exc){
                bool retained=lfd>=0 && budget.http_req_bytes>before_send;
                if(lfd>=0 && !retained && !rollback_sync_record(qpath,start)){close(lfd);budget_destroy(&budget);return 15;}
                if(lfd>=0)close(lfd);
                budget_destroy(&budget);
                fprintf(stderr,"[VAYU-E%03d] Budget exceeded on sync%s\n",b_exc?10:16,retained?"; operation retained for replay":"");return b_exc?10:16;
            }
            if(!pending && hrc==0 && st_code>=200 && st_code<300){
                if(lfd>=0 && !rollback_sync_record(qpath,start)){close(lfd);budget_destroy(&budget);fprintf(stderr,"[VAYU-E015] Acknowledged sync queue cleanup failed\n");return 15;}
                if(dpath[0])(void)cas_write_blob_atomic(dpath,wall_ms()+86400000LL,body);
            } else {
                if(lfd<0){budget_destroy(&budget);fprintf(stderr,"[VAYU-E015] Sync failed (HTTP %d) and no --cache dir for offline queue\n",st_code);return 15;}
                offline_queued++;
            }
            if(lfd>=0)close(lfd);
        } else {
            if (!budget_reserve_call(&budget)) { budget_destroy(&budget); return 9; }
            if (!budget_reserve_bytes(&budget, (int64_t)bl)) { budget_destroy(&budget); fprintf(stderr, "[VAYU-E010] Wire budget exceeded on sim sync\n"); return 10; }
            budget_record_metric(&budget, 4, (int64_t)bl);
        }
    }

    double elapsed = now_ms() - t0;
    int64_t total_http = budget.http_req_bytes + budget.http_resp_bytes;
    int64_t compat_wire = live_http ? total_http : budget.sim_est_bytes;
    int total_attempts = budget.used_calls;
    if (ast->budget.has_budget) {
        if (ast->budget.has_max_wire && budget.reserved_wire > ast->budget.max_wire_bytes) {
            budget_destroy(&budget); fprintf(stderr, "[VAYU-E010] Wire budget exceeded\n"); return 10;
        }
        if (ast->budget.has_max_rtt && elapsed > (double)ast->budget.max_rtt_ms) {
            budget_destroy(&budget); fprintf(stderr, "[VAYU-E016] RTT deadline exceeded\n"); return 16;
        }
    }

    char emit_str[MAX_VAL_STR * 2 + 16];
    if (ast->emit_var[0] ? !serialize_step_payload_json(ast,&env,ast->emit_var,emit_str,sizeof(emit_str)) : !format_value_json(NULL,emit_str,sizeof(emit_str))) {
        budget_destroy(&budget); fprintf(stderr, "[VAYU-E004] Emit JSON serialization overflow\n"); return 4;
    }

    /* R14 FIX: Separate COMPLETED ("OK", rc=0) from PENDING (queued offline, rc=22)! */
    const char *final_status = (offline_queued > 0) ? "PENDING" : "OK";
    int final_rc = (offline_queued > 0) ? 22 : 0;

    /* R13 FIX: Standards-compliant JSON-escaped receipt! */
    char receipt_hex[65] = "none";
    if (receipt_path) {
        char payload[3072], payload_esc[6144];
        int pl = snprintf(payload, sizeof(payload), "flow=%s|mode=%s|src=%s|emit=%s|invar=%d|wire=%lld|status=%s",
                          ast->name, live_http ? "live" : "sim", ast->source_sha256, emit_str,
                          ast->invariant_count, (long long)compat_wire, final_status);
        if (pl <= 0 || (size_t)pl >= sizeof(payload) || !json_escape_string(payload, payload_esc, sizeof(payload_esc))) {
            budget_destroy(&budget); fprintf(stderr, "[VAYU-E014] Receipt serialization overflow\n"); return 14;
        }
        sha256_hex((const uint8_t *)payload, (size_t)pl, receipt_hex);
        FILE *rf = fopen(receipt_path, "wb");
        bool rok = rf && (fprintf(rf, "{\"payload\":%s,\"receipt_sha256\":\"%s\"}\n", payload_esc, receipt_hex) > 0) && (fflush(rf) == 0);
        if (rf && fclose(rf) != 0) rok = false;
        if (!rok) { budget_destroy(&budget); fprintf(stderr, "[VAYU-E014] Receipt write failed: %s\n", receipt_path); return 14; }
    }

    printf("{\"flow\":\"%s\",\"mode\":\"%s\",\"status\":\"%s\",\"emit\":%s,\"time_ms\":%.3f,"
           "\"attempts\":%d,\"coalesced\":%d,\"cache_hits\":%d,\"checkpoint_hits\":%d,\"pipes_executed\":%d,"
           "\"tier_local_hits\":%d,\"tier_cloud_escalations\":%d,\"wire_bytes\":%lld,"
           "\"http_req_bytes\":%lld,\"http_resp_bytes\":%lld,\"ipc_bytes\":%lld,\"sim_est_bytes\":%lld,"
           "\"etag_304_hits\":%d,\"offline_queued\":%d,\"delta_skipped\":%d,\"invariants_passed\":%d,\"receipt_sha256\":\"%s\"}\n",
           ast->name, live_http ? "live" : "sim", final_status, emit_str, elapsed, total_attempts, rep->coalesced_count,
           cache_hits, ckpt_hits, pipes_executed, tier_local_hits, tier_cloud_escalations,
           (long long)compat_wire, (long long)budget.http_req_bytes, (long long)budget.http_resp_bytes,
           (long long)budget.ipc_bytes, (long long)budget.sim_est_bytes,
           etag_304_hits, offline_queued, delta_skipped, ast->invariant_count, receipt_hex);
    budget_destroy(&budget);
    return final_rc;
}

/* ============================================================================
 * PART 2: COMPILER, TRUE NATIVE AST-TO-C CODEGEN, RECEIPT, CRDT, AUDIT & CLI
 * ============================================================================ */

static bool is_valid_ident(const char *s) {
    if (!s || (!isalpha((unsigned char)s[0]) && s[0] != '_')) return false;
    for (size_t i = 1; s[i]; i++) if (!isalnum((unsigned char)s[i]) && s[i] != '_') return false;
    return strlen(s) < MAX_IDENT;
}

static bool extract_host(const char *url, char *out, size_t out_sz) {
    const char *p = strstr(url, "://");
    p = p ? (p + 3) : url;
    size_t i = 0;
    while (p[i] && p[i] != '/' && p[i] != ':' && i + 1 < out_sz) { out[i] = p[i]; i++; }
    out[i] = '\0';
    return i > 0;
}

static bool parse_size_bytes(const char *tok, int64_t *out) {
    if (!tok || !*tok || !isdigit((unsigned char)tok[0])) return false;
    errno = 0; char *end = NULL;
    long long v = strtoll(tok, &end, 10);
    if (errno == ERANGE || !end || end == tok || v < 0) return false;
    int64_t mult = 0;
    if (strcmp(end, "B") == 0) mult = 1LL;
    else if (strcmp(end, "KB") == 0) mult = 1024LL;
    else if (strcmp(end, "MB") == 0) mult = 1024LL * 1024LL;
    else return false;
    if (v > LLONG_MAX / mult) return false;
    *out = (int64_t)v * mult;
    return true;
}

static bool parse_time_ms(const char *tok, int64_t *out, bool allow_rparen) {
    if (!tok || !*tok || !isdigit((unsigned char)tok[0])) return false;
    errno = 0; char *end = NULL;
    long long v = strtoll(tok, &end, 10);
    if (errno == ERANGE || !end || end == tok || v < 0) return false;
    int64_t mult = 0;
    const char *after = NULL;
    if (strncmp(end, "ms", 2) == 0) { mult = 1LL; after = end + 2; }
    else if (*end == 's') { mult = 1000LL; after = end + 1; }
    else if (*end == 'm') { mult = 60000LL; after = end + 1; }
    else return false;
    if (allow_rparen) {
        if (*after != ')') return false;
    } else {
        if (*after != '\0') return false;
    }
    if (v > LLONG_MAX / mult) return false;
    *out = (int64_t)v * mult;
    return true;
}

static bool parse_nonneg_int(const char *tok, int *out) {
    if (!tok || !*tok || !isdigit((unsigned char)tok[0])) return false;
    errno = 0; char *end = NULL;
    long long v = strtoll(tok, &end, 10);
    if (errno == ERANGE || !end || end == tok || *end != '\0' || v < 0 || v > INT_MAX) return false;
    *out = (int)v;
    return true;
}

static char *read_source_strict(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
    long sz = ftell(f);
    if (sz < 0 || sz > 4 * 1024 * 1024) { fclose(f); return NULL; }
    if (fseek(f, 0, SEEK_SET) != 0) { fclose(f); return NULL; }
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) { fclose(f); return NULL; }
    size_t n = fread(buf, 1, (size_t)sz, f);
    int ferr = ferror(f);
    fclose(f);
    if (ferr || n != (size_t)sz) { free(buf); return NULL; }
    if (memchr(buf, '\0', n) != NULL) {
        fprintf(stderr, "[VAYU-E001] Invalid embedded NUL byte in source file\n");
        free(buf); return NULL;
    }
    buf[n] = '\0';
    if (out_len) *out_len = n;
    return buf;
}

/* ============================================================================
 * 10. TYPED EXPRESSION EVALUATOR (R10, S15, S16: SHORT-CIRCUIT, ESCAPES, NO TRUNC)
 * ============================================================================ */

typedef struct {
    const char *p;
    const ValEnv *env;
    bool dry_check;
    bool ok;
    char err[128];
} ExprParser;

static void ep_ws(ExprParser *ep) { while (*ep->p && isspace((unsigned char)*ep->p)) ep->p++; }
static Value ep_or(ExprParser *ep);

static Value ep_primary(ExprParser *ep) {
    Value zero = { .kind = VAL_INT, .i_val = 0, .b_val = false, .s_val = {0} };
    ep_ws(ep);
    if (!ep->ok) return zero;

    if (*ep->p == '(') {
        ep->p++;
        Value v = ep_or(ep);
        ep_ws(ep);
        if (*ep->p != ')') { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Missing ')'"); return zero; }
        ep->p++;
        return v;
    }
    if (*ep->p == '-') {
        ep->p++;
        ep_ws(ep);
        if (strncmp(ep->p, "9223372036854775808", 19) == 0 && !isdigit((unsigned char)ep->p[19])) {
            ep->p += 19;
            Value v = { .kind = VAL_INT, .i_val = INT64_MIN, .b_val = false, .s_val = {0} };
            return v;
        }
        Value v = ep_primary(ep);
        if (!ep->ok) return zero;
        if (v.kind != VAL_INT) { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Unary '-' requires int"); return zero; }
        if (!ep->dry_check && !chk_neg(v.i_val, &v.i_val)) {
            ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Integer negation overflow"); return zero;
        }
        return v;
    }
    if (*ep->p == '!') {
        ep->p++;
        Value v = ep_primary(ep);
        if (!ep->ok) return zero;
        if (!ep->dry_check && v.kind == VAL_STR) { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Logical '!' invalid on str"); return zero; }
        Value r = { .kind = VAL_BOOL, .i_val = 0, .b_val = (v.kind == VAL_BOOL ? !v.b_val : !v.i_val), .s_val = {0} };
        return r;
    }
    if (*ep->p == '"') {
        /* R10 & S16 FIX: Support string escapes and EXPLICITLY reject oversized literals (0 silent truncation!) */
        ep->p++;
        Value v = { .kind = VAL_STR, .i_val = 0, .b_val = false, .s_val = {0} };
        size_t k = 0;
        while (*ep->p && *ep->p != '"') {
            char ch = *ep->p++;
            if (ch == '\\') {
                char esc = *ep->p++;
                if (!esc) { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Unterminated escape"); return zero; }
                if (esc == 'n') ch = '\n';
                else if (esc == 't') ch = '\t';
                else if (esc == 'r') ch = '\r';
                else if (esc == '"' || esc == '\\') ch = esc;
                else { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Unsupported string escape"); return zero; }
            }
            if (k + 1 >= sizeof(v.s_val)) {
                ep->ok = false; snprintf(ep->err, sizeof(ep->err), "String literal exceeds max capacity (%zuB)", sizeof(v.s_val) - 1);
                return zero;
            }
            v.s_val[k++] = ch;
        }
        if (*ep->p != '"') { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Unterminated string literal"); return zero; }
        ep->p++;
        v.s_val[k] = '\0';
        return v;
    }
    if (isdigit((unsigned char)*ep->p)) {
        errno = 0; char *end = NULL;
        long long n = strtoll(ep->p, &end, 10);
        if (errno == ERANGE || end == ep->p) { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Integer literal overflow"); return zero; }
        if (*end == '.') { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Float literals unsupported"); return zero; }
        ep->p = end;
        Value v = { .kind = VAL_INT, .i_val = (int64_t)n, .b_val = false, .s_val = {0} };
        return v;
    }
    if (isalpha((unsigned char)*ep->p) || *ep->p == '_') {
        char name[128] = {0}; int k = 0;
        while ((isalnum((unsigned char)*ep->p) || *ep->p == '_' || *ep->p == '.') && k + 1 < (int)sizeof(name))
            name[k++] = *ep->p++;
        if (strcmp(name, "true") == 0)  { Value v = { .kind = VAL_BOOL, .i_val = 1, .b_val = true }; return v; }
        if (strcmp(name, "false") == 0) { Value v = { .kind = VAL_BOOL, .i_val = 0, .b_val = false }; return v; }
        if (ep->dry_check) return zero;
        const Value *found = env_get(ep->env, name);
        if (!found) { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Undefined runtime value '%.60s'", name); return zero; }
        return *found;
    }
    ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Unexpected token in expression");
    return zero;
}

static Value ep_mul(ExprParser *ep) {
    Value v = ep_primary(ep);
    while (ep->ok) {
        ep_ws(ep);
        char op = *ep->p;
        if (op != '*' && op != '/' && op != '%') break;
        ep->p++;
        Value r = ep_primary(ep);
        if (!ep->ok) return v;
        if (ep->dry_check) continue;
        if (v.kind != VAL_INT || r.kind != VAL_INT) { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Arithmetic requires int"); return v; }
        int64_t out = 0;
        bool ok = (op == '*') ? chk_mul(v.i_val, r.i_val, &out)
                : (op == '/') ? chk_div(v.i_val, r.i_val, &out)
                              : chk_mod(v.i_val, r.i_val, &out);
        if (!ok) { ep->ok = false; snprintf(ep->err, sizeof(ep->err), (op == '*' ? "Integer multiplication overflow" : "Division/modulo by zero or overflow")); return v; }
        v.i_val = out;
    }
    return v;
}

static Value ep_add(ExprParser *ep) {
    Value v = ep_mul(ep);
    while (ep->ok) {
        ep_ws(ep);
        char op = *ep->p;
        if (op != '+' && op != '-') break;
        ep->p++;
        Value r = ep_mul(ep);
        if (!ep->ok) return v;
        if (ep->dry_check) continue;
        if (v.kind != VAL_INT || r.kind != VAL_INT) { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Arithmetic requires int"); return v; }
        int64_t out = 0;
        bool ok = (op == '+') ? chk_add(v.i_val, r.i_val, &out) : chk_sub(v.i_val, r.i_val, &out);
        if (!ok) { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Integer addition/subtraction overflow"); return v; }
        v.i_val = out;
    }
    return v;
}

static bool is_cmp_start(const char *p) {
    return strncmp(p, "==", 2) == 0 || strncmp(p, "!=", 2) == 0 ||
           strncmp(p, "<=", 2) == 0 || strncmp(p, ">=", 2) == 0 ||
           (*p == '<' && p[1] != '=') || (*p == '>' && p[1] != '=');
}

static Value ep_cmp(ExprParser *ep) {
    Value l = ep_add(ep);
    if (!ep->ok) return l;
    ep_ws(ep);
    int op = 0;
    if (strncmp(ep->p, "==", 2) == 0) { op = 1; ep->p += 2; }
    else if (strncmp(ep->p, "!=", 2) == 0) { op = 2; ep->p += 2; }
    else if (strncmp(ep->p, "<=", 2) == 0) { op = 3; ep->p += 2; }
    else if (strncmp(ep->p, ">=", 2) == 0) { op = 4; ep->p += 2; }
    else if (*ep->p == '<') { op = 5; ep->p += 1; }
    else if (*ep->p == '>') { op = 6; ep->p += 1; }
    else return l;

    Value r = ep_add(ep);
    if (!ep->ok) return l;
    ep_ws(ep);
    if (is_cmp_start(ep->p)) {
        ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Chained comparisons are forbidden; use &&");
        return l;
    }
    Value res = { .kind = VAL_BOOL, .i_val = 0, .b_val = false };
    if (ep->dry_check) return res;
    if (l.kind != r.kind) { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Type mismatch in comparison"); return res; }
    bool b = false;
    if (l.kind == VAL_INT) {
        if (op == 1) b = (l.i_val == r.i_val);
        else if (op == 2) b = (l.i_val != r.i_val);
        else if (op == 3) b = (l.i_val <= r.i_val);
        else if (op == 4) b = (l.i_val >= r.i_val);
        else if (op == 5) b = (l.i_val <  r.i_val);
        else if (op == 6) b = (l.i_val >  r.i_val);
    } else if (l.kind == VAL_BOOL) {
        if (op == 1) b = (l.b_val == r.b_val);
        else if (op == 2) b = (l.b_val != r.b_val);
        else { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Ordering op invalid on bool"); return res; }
    } else {
        int c = strcmp(l.s_val, r.s_val);
        if (op == 1) b = (c == 0);
        else if (op == 2) b = (c != 0);
        else { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Ordering op invalid on str"); return res; }
    }
    res.b_val = b; res.i_val = b ? 1 : 0;
    return res;
}

/* S15 FIX: True short-circuit && and || evaluation! */
static Value ep_and(ExprParser *ep) {
    Value v = ep_cmp(ep);
    while (ep->ok) {
        ep_ws(ep);
        if (strncmp(ep->p, "&&", 2) != 0) break;
        ep->p += 2;
        if (!ep->dry_check && v.kind == VAL_STR) { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Logical '&&' invalid on str"); return v; }
        bool lb = (v.kind == VAL_BOOL) ? v.b_val : (v.i_val != 0);
        if (!ep->dry_check && !lb) {
            bool saved = ep->dry_check; ep->dry_check = true;
            ep_cmp(ep);
            ep->dry_check = saved;
            v.kind = VAL_BOOL; v.b_val = false; v.i_val = 0;
            continue;
        }
        Value r = ep_cmp(ep);
        if (!ep->ok) return v;
        if (!ep->dry_check && r.kind == VAL_STR) { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Logical '&&' invalid on str"); return v; }
        bool rb = (r.kind == VAL_BOOL) ? r.b_val : (r.i_val != 0);
        v.kind = VAL_BOOL; v.b_val = (lb && rb); v.i_val = v.b_val ? 1 : 0;
    }
    return v;
}

static Value ep_or(ExprParser *ep) {
    Value v = ep_and(ep);
    while (ep->ok) {
        ep_ws(ep);
        if (strncmp(ep->p, "||", 2) != 0) break;
        ep->p += 2;
        if (!ep->dry_check && v.kind == VAL_STR) { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Logical '||' invalid on str"); return v; }
        bool lb = (v.kind == VAL_BOOL) ? v.b_val : (v.i_val != 0);
        if (!ep->dry_check && lb) {
            bool saved = ep->dry_check; ep->dry_check = true;
            ep_and(ep);
            ep->dry_check = saved;
            v.kind = VAL_BOOL; v.b_val = true; v.i_val = 1;
            continue;
        }
        Value r = ep_and(ep);
        if (!ep->ok) return v;
        if (!ep->dry_check && r.kind == VAL_STR) { ep->ok = false; snprintf(ep->err, sizeof(ep->err), "Logical '||' invalid on str"); return v; }
        bool rb = (r.kind == VAL_BOOL) ? r.b_val : (r.i_val != 0);
        v.kind = VAL_BOOL; v.b_val = (lb || rb); v.i_val = v.b_val ? 1 : 0;
    }
    return v;
}

static bool eval_expr(const char *expr, const ValEnv *env, bool dry_check, Value *out, char *err_buf, size_t err_sz) {
    if (!expr || !*expr) { if (err_buf) snprintf(err_buf, err_sz, "Empty expression"); return false; }
    ExprParser ep = { .p = expr, .env = env, .dry_check = dry_check, .ok = true, .err = {0} };
    Value v = ep_or(&ep);
    ep_ws(&ep);
    if (!ep.ok || *ep.p != '\0') {
        if (err_buf) snprintf(err_buf, err_sz, "%s", ep.err[0] ? ep.err : "Trailing tokens in expression");
        return false;
    }
    if (out) *out = v;
    return true;
}

/* ============================================================================
 * 11. STRICT VAYU PARSER & STATIC VERIFIER (S08, S13, S16 FIXED)
 * ============================================================================ */

static bool parse_projection_and_directives(StepDecl *st, char *mods, int line_no) {
    bool seen_proj = false, seen_cache = false, seen_retry = false;
    char *p = mods;
    while (p && *p) {
        while (*p && isspace((unsigned char)*p)) p++;
        if (!*p) break;
        if (strncmp(p, "::", 2) == 0) {
            if (seen_proj) { fprintf(stderr, "[VAYU-E001] Line %d: Duplicate projection\n", line_no); return false; }
            seen_proj = true;
            p += 2;
            while (*p && isspace((unsigned char)*p)) p++;
            if (*p != '{') { fprintf(stderr, "[VAYU-E001] Line %d: Expected '{' after '::'\n", line_no); return false; }
            char *rb = strchr(p + 1, '}');
            if (!rb) { fprintf(stderr, "[VAYU-E001] Line %d: Unterminated projection\n", line_no); return false; }
            char fbuf[MAX_STR];
            size_t flen = (size_t)(rb - (p + 1));
            if (flen == 0 || flen >= sizeof(fbuf)) { fprintf(stderr, "[VAYU-E001] Line %d: Invalid projection length\n", line_no); return false; }
            memcpy(fbuf, p + 1, flen); fbuf[flen] = '\0';
            char *fp = fbuf;
            while (fp) {
                char *cm = strchr(fp, ',');
                if (cm) *cm = '\0';
                char *clean_f = trim_inplace(fp);
                fp = cm ? (cm + 1) : NULL;
                if (!*clean_f) { fprintf(stderr, "[VAYU-E001] Line %d: Empty field in projection\n", line_no); return false; }
                if (!is_valid_ident(clean_f) || st->field_count >= MAX_FIELDS) {
                    fprintf(stderr, "[VAYU-E001] Line %d: Invalid/excess field '%s'\n", line_no, clean_f);
                    return false;
                }
                for (int df = 0; df < st->field_count; df++) {
                    if (strcmp(st->fields[df], clean_f) == 0) {
                        fprintf(stderr, "[VAYU-E001] Line %d: Duplicate projected field '%s'\n", line_no, clean_f);
                        return false;
                    }
                }
                snprintf(st->fields[st->field_count++], MAX_IDENT, "%s", clean_f);
            }
            p = rb + 1;
        } else if (strncmp(p, "@cache(", 7) == 0) {
            if (seen_cache) { fprintf(stderr, "[VAYU-E001] Line %d: Duplicate @cache directive\n", line_no); return false; }
            seen_cache = true;
            char *rp = strchr(p + 7, ')');
            if (!rp) { fprintf(stderr, "[VAYU-E004] Line %d: Unterminated @cache\n", line_no); return false; }
            int64_t ms = 0, expiry = 0;
            if (!parse_time_ms(p + 7, &ms, true) || !chk_add(wall_ms(), ms, &expiry)) {
                fprintf(stderr, "[VAYU-E004] Line %d: Invalid or out-of-range @cache duration\n", line_no);
                return false;
            }
            st->cache_ttl_ms = ms;
            p = rp + 1;
        } else if (strncmp(p, "@retry(", 7) == 0) {
            if (seen_retry) { fprintf(stderr, "[VAYU-E001] Line %d: Duplicate @retry directive\n", line_no); return false; }
            seen_retry = true;
            char *rp = strchr(p + 7, ')');
            if (!rp) { fprintf(stderr, "[VAYU-E004] Line %d: Unterminated @retry\n", line_no); return false; }
            char rbuf[32]; size_t rl = (size_t)(rp - (p + 7));
            if (rl == 0 || rl >= sizeof(rbuf)) return false;
            memcpy(rbuf, p + 7, rl); rbuf[rl] = '\0';
            int r = 0;
            if (!parse_nonneg_int(rbuf, &r) || r < 1 || r > 20) {
                fprintf(stderr, "[VAYU-E004] Line %d: Invalid @retry count\n", line_no);
                return false;
            }
            st->retry_count = r;
            p = rp + 1;
        } else {
            fprintf(stderr, "[VAYU-E001] Line %d: Unknown or malformed fetch modifier '%s'\n", line_no, p);
            return false;
        }
    }
    return true;
}

static bool parse_budget_kv(BudgetRule *b, char *k, char *v, int line_no) {
    if (strcmp(k, "max_wire") == 0) {
        if (b->has_max_wire) { fprintf(stderr, "[VAYU-E001] Line %d: Duplicate max_wire\n", line_no); return false; }
        if (!parse_size_bytes(v, &b->max_wire_bytes)) { fprintf(stderr, "[VAYU-E004] Line %d: Invalid max_wire '%s'\n", line_no, v); return false; }
        b->has_max_wire = true; return true;
    }
    if (strcmp(k, "max_calls") == 0) {
        if (b->has_max_calls) { fprintf(stderr, "[VAYU-E001] Line %d: Duplicate max_calls\n", line_no); return false; }
        if (!parse_nonneg_int(v, &b->max_calls)) { fprintf(stderr, "[VAYU-E004] Line %d: Invalid max_calls '%s'\n", line_no, v); return false; }
        b->has_max_calls = true; return true;
    }
    if (strcmp(k, "max_rtt") == 0) {
        if (b->has_max_rtt) { fprintf(stderr, "[VAYU-E001] Line %d: Duplicate max_rtt\n", line_no); return false; }
        if (!parse_time_ms(v, &b->max_rtt_ms, false)) { fprintf(stderr, "[VAYU-E004] Line %d: Invalid max_rtt '%s'\n", line_no, v); return false; }
        b->has_max_rtt = true; return true;
    }
    fprintf(stderr, "[VAYU-E001] Line %d: Unknown budget key '%s'\n", line_no, k);
    return false;
}

static int parse_vayu_source(const char *src, size_t src_len, FlowAST *ast) {
    memset(ast, 0, sizeof(*ast));
    sha256_hex((const uint8_t *)src, src_len, ast->source_sha256);

    char *copy = strdup(src);
    if (!copy) return 1;

    bool in_flow = false, flow_closed = false, in_budget = false;
    int line_no = 0;
    char *cur = copy;

    /* S16 FIX: Walk line-by-line preserving empty line numbers cleanly! */
    while (cur) {
        char *nl = strchr(cur, '\n');
        char *raw = cur;
        if (nl) { *nl = '\0'; cur = nl + 1; } else { cur = NULL; }
        line_no++;
        size_t rlen = strlen(raw);
        if (rlen > 0 && raw[rlen - 1] == '\r') raw[--rlen] = '\0';
        /* Strip # comments outside quotes, handling escaped \" properly (S16) */
        bool in_q = false;
        for (char *c = raw; *c; c++) {
            if (*c == '\\' && in_q && c[1]) { c++; continue; }
            if (*c == '"') in_q = !in_q;
            else if (*c == '#' && !in_q) { *c = '\0'; break; }
        }
        if (strlen(raw) >= MAX_EXPR) {
            fprintf(stderr, "[VAYU-E001] Line %d: Statement exceeds max length (%d bytes)\n", line_no, MAX_EXPR);
            free(copy); return 1;
        }
        char *line = trim_inplace(raw);
        char legacy[MAX_EXPR + 32];
        if (strncmp(line, "step ", 5) == 0) {
            char *eq = strchr(line + 5, '=');
            if (!eq) { free(copy); return 1; }
            char *rhs = trim_inplace(eq + 1);
            const char *kind = NULL; size_t skip = 0;
            if (strncmp(rhs, "compute ", 8) == 0) { kind = "compute"; skip = 8; }
            else if (strncmp(rhs, "fetch ", 6) == 0) { kind = "fetch"; skip = 6; }
            else if (strncmp(rhs, "call ", 5) == 0) { kind = "fetch"; skip = 5; }
            else if (strncmp(rhs, "reason ", 7) == 0) { kind = "reason"; skip = 7; }
            if (!kind) { free(copy); return 1; }
            *eq = '\0';
            int n = snprintf(legacy, sizeof(legacy), "%s %s = %s", kind, trim_inplace(line + 5), rhs + skip);
            if (n < 0 || (size_t)n >= sizeof(legacy)) { free(copy); return 1; }
            line = legacy;
        }
        if (*line == '\0') continue;

        size_t len = strlen(line);
        if (len > 0 && line[len - 1] == ';') { line[--len] = '\0'; line = trim_inplace(line); }

        if (!in_flow) {
            if (flow_closed) { fprintf(stderr, "[VAYU-E001] Line %d: Unexpected trailing tokens/duplicate flow\n", line_no); free(copy); return 1; }
            if (strncmp(line, "flow ", 5) == 0) {
                char *brace = strchr(line, '{');
                if (!brace || trim_inplace(brace + 1)[0] != '\0') { fprintf(stderr, "[VAYU-E001] Line %d: Malformed flow header\n", line_no); free(copy); return 1; }
                *brace = '\0';
                char *fname = trim_inplace(line + 5);
                if (!is_valid_ident(fname)) { fprintf(stderr, "[VAYU-E001] Line %d: Invalid flow name\n", line_no); free(copy); return 1; }
                snprintf(ast->name, sizeof(ast->name), "%s", fname);
                in_flow = true;
                continue;
            }
            fprintf(stderr, "[VAYU-E001] Line %d: Expected `flow <Name> {`\n", line_no);
            free(copy); return 1;
        }

        if (in_budget) {
            if (strcmp(line, "}") == 0) { in_budget = false; continue; }
            char *colon = strchr(line, ':');
            if (!colon) { fprintf(stderr, "[VAYU-E001] Line %d: Invalid budget entry\n", line_no); free(copy); return 1; }
            *colon = '\0';
            if (!parse_budget_kv(&ast->budget, trim_inplace(line), trim_inplace(colon + 1), line_no)) { free(copy); return 4; }
            fprintf(stderr,"[VAYU-E001] Line %d: Expected flow declaration\n",line_no); free(copy); return 1;
        }

        if (strcmp(line, "}") == 0) { in_flow = false; flow_closed = true; continue; }

        if (strncmp(line, "allow ", 6) == 0) {
            char *p = trim_inplace(line + 6), *q1 = strchr(p, '"'), *q2 = q1 ? strchr(q1 + 1, '"') : NULL;
            bool paren = q1 && q1 > p && q1[-1] == '(';
            if (!q1 || !q2 || (paren ? strcmp(trim_inplace(q2 + 1), ")") != 0 : trim_inplace(q2 + 1)[0] != '\0') || ast->allow_count >= MAX_ALLOW) {
                fprintf(stderr, "[VAYU-E001] Line %d: Invalid or excess allow rule\n", line_no); free(copy); return 1;
            }
            if (paren) q1[-1] = '\0';
            *q1 = '\0'; *q2 = '\0';
            char *kind = trim_inplace(p), *target = q1 + 1;
            if ((strcmp(kind, "net") != 0 && strcmp(kind, "mcp") != 0) || !target[0] || strlen(target) >= sizeof(ast->allows[0].target)) {
                fprintf(stderr, "[VAYU-E001] Line %d: Invalid allow kind/target\n", line_no); free(copy); return 1;
            }
            snprintf(ast->allows[ast->allow_count].kind, sizeof(ast->allows[0].kind), "%s", kind);
            snprintf(ast->allows[ast->allow_count].target, sizeof(ast->allows[0].target), "%s", target);
            ast->allow_count++;
            continue;
        }

        if (strncmp(line, "budget", 6) == 0 && (line[6] == ' ' || line[6] == '{')) {
            if (ast->budget.has_budget) { fprintf(stderr, "[VAYU-E001] Line %d: Duplicate budget block\n", line_no); free(copy); return 1; }
            char *lb = strchr(line, '{');
            if (!lb) { fprintf(stderr, "[VAYU-E001] Line %d: Malformed budget block\n", line_no); free(copy); return 1; }
            ast->budget.has_budget = true;
            char *rb = strchr(lb + 1, '}');
            if (rb) {
                if (trim_inplace(rb + 1)[0] != '\0') { fprintf(stderr, "[VAYU-E001] Line %d: Trailing junk after budget\n", line_no); free(copy); return 1; }
                *rb = '\0';
                char *bsave = NULL;
                for (char *item = strtok_r(lb + 1, ",;", &bsave); item; item = strtok_r(NULL, ",;", &bsave)) {
                    char *clean = trim_inplace(item); if (!*clean) continue;
                    char *col = strchr(clean, ':');
                    if (!col) { fprintf(stderr, "[VAYU-E001] Line %d: Invalid budget entry\n", line_no); free(copy); return 1; }
                    *col = '\0';
                    if (!parse_budget_kv(&ast->budget, trim_inplace(clean), trim_inplace(col + 1), line_no)) { free(copy); return 4; }
                }
            } else {
                if (trim_inplace(lb + 1)[0] != '\0') { fprintf(stderr, "[VAYU-E001] Line %d: Malformed budget opening\n", line_no); free(copy); return 1; }
                in_budget = true;
            }
            continue;
        }

        if (strncmp(line, "source ", 7) == 0) {
            char *eq = strchr(line + 7, '='), *q1 = eq ? strchr(eq + 1, '"') : NULL, *q2 = q1 ? strchr(q1 + 1, '"') : NULL;
            if (!eq || !q1 || !q2 || trim_inplace(q2 + 1)[0] != '\0' || ast->source_count >= MAX_SOURCES) {
                fprintf(stderr, "[VAYU-E001] Line %d: Invalid source\n", line_no); free(copy); return 1;
            }
            *eq = '\0'; *q2 = '\0';
            char *sname = trim_inplace(line + 7), *url = q1 + 1;
            if (!is_valid_ident(sname) || !extract_host(url, ast->sources[ast->source_count].host, sizeof(ast->sources[0].host))) {
                fprintf(stderr, "[VAYU-E001] Line %d: Invalid source ident/url\n", line_no); free(copy); return 1;
            }
            for (int d = 0; d < ast->source_count; d++) {
                if (strcmp(ast->sources[d].name, sname) == 0) { fprintf(stderr, "[VAYU-E001] Line %d: Duplicate source '%s'\n", line_no, sname); free(copy); return 1; }
            }
            snprintf(ast->sources[ast->source_count].name, MAX_IDENT, "%s", sname);
            snprintf(ast->sources[ast->source_count].url, MAX_STR, "%s", url);
            ast->source_count++;
            continue;
        }

        if (strncmp(line, "mcp ", 4) == 0) {
            char *old_eq = strchr(line + 4, '=');
            if (old_eq) {
                char *old_rhs = trim_inplace(old_eq + 1);
                if (strncmp(old_rhs, "\"stdio://", 9) == 0) {
                    char *end = strchr(old_rhs + 9, '"');
                    if (!end || trim_inplace(end + 1)[0] != '\0') { free(copy); return 1; }
                    *end = '\0'; *old_eq = '\0';
                    int n = snprintf(legacy, sizeof(legacy), "%s = stdio(\"%s\")", trim_inplace(line), old_rhs + 9);
                    if (n < 0 || (size_t)n >= sizeof(legacy)) { free(copy); return 1; }
                    line = legacy;
                }
            }
            char *eq = strchr(line + 4, '='), *lp = eq ? strchr(eq + 1, '(') : NULL, *rp = lp ? strchr(lp + 1, ')') : NULL;
            if (!eq || !lp || !rp || trim_inplace(rp + 1)[0] != '\0' || ast->mcp_count >= MAX_MCPS) {
                fprintf(stderr, "[VAYU-E001] Line %d: Invalid mcp declaration\n", line_no); free(copy); return 1;
            }
            *eq = '\0'; *lp = '\0'; *rp = '\0';
            char *mname = trim_inplace(line + 4), *trans = trim_inplace(eq + 1);
            char *q1 = strchr(lp + 1, '"'), *q2 = q1 ? strchr(q1 + 1, '"') : NULL;
            if (!is_valid_ident(mname) || (strcmp(trans, "stdio") != 0 && strcmp(trans, "mcp_stdio") != 0) || !q1 || !q2) {
                fprintf(stderr, "[VAYU-E001] Line %d: Invalid mcp syntax\n", line_no); free(copy); return 1;
            }
            for (int d = 0; d < ast->mcp_count; d++) {
                if (strcmp(ast->mcps[d].name, mname) == 0) { fprintf(stderr, "[VAYU-E001] Line %d: Duplicate mcp '%s'\n", line_no, mname); free(copy); return 1; }
            }
            *q2 = '\0';
            snprintf(ast->mcps[ast->mcp_count].name, MAX_IDENT, "%s", mname);
            snprintf(ast->mcps[ast->mcp_count].transport, sizeof(ast->mcps[0].transport), "%s", trans);
            snprintf(ast->mcps[ast->mcp_count].command, MAX_STR, "%s", q1 + 1);
            ast->mcps[ast->mcp_count].line = line_no;
            ast->mcp_count++;
            continue;
        }

        if (strncmp(line, "fetch ", 6) == 0) {
            if (ast->step_count >= MAX_STEPS) { fprintf(stderr, "[VAYU-E001] Line %d: Too many steps\n", line_no); free(copy); return 1; }
            char *eq = strchr(line + 6, '=');
            if (!eq) { fprintf(stderr, "[VAYU-E001] Line %d: Invalid fetch\n", line_no); free(copy); return 1; }
            *eq = '\0';
            char *vname = trim_inplace(line + 6), *rhs = trim_inplace(eq + 1);
            if (!is_valid_ident(vname)) { fprintf(stderr, "[VAYU-E001] Line %d: Invalid fetch var\n", line_no); free(copy); return 1; }
            for (int k = 0; k < ast->step_count; k++)
                if (strcmp(ast->steps[k].var, vname) == 0) { fprintf(stderr, "[VAYU-E001] Line %d: Duplicate step '%s'\n", line_no, vname); free(copy); return 1; }

            char *lp = strchr(rhs, '('), *rp = NULL;
            bool in_quote=false;
            for (char *q=lp?lp+1:NULL; q && *q; q++) {
                if (in_quote && *q=='\\' && q[1]) { q++; continue; }
                if (*q=='"') in_quote=!in_quote;
                else if (!in_quote && *q==')') { rp=q; break; }
            }
            if (!lp || !rp) { fprintf(stderr, "[VAYU-E001] Line %d: Missing () in fetch\n", line_no); free(copy); return 1; }
            *lp = '\0'; *rp = '\0';
            char *target = trim_inplace(rhs), *params = trim_inplace(lp + 1), *mods = trim_inplace(rp + 1);
            char *dot = strchr(target, '.');

            StepDecl *st = &ast->steps[ast->step_count];
            memset(st, 0, sizeof(*st));
            st->coalesced_with = -1; st->line = line_no;
            snprintf(st->var, MAX_IDENT, "%s", vname);
            snprintf(st->params, MAX_STR, "%s", params);
            if (dot) {
                *dot = '\0';
                st->kind = STEP_MCP_CALL;
                if(!is_valid_ident(trim_inplace(target)) || !is_valid_ident(trim_inplace(dot+1))){free(copy);return 1;}
                snprintf(st->source, MAX_IDENT, "%s", trim_inplace(target));
                snprintf(st->tool, MAX_IDENT, "%s", trim_inplace(dot + 1));
                if (!is_valid_ident(st->source) || !is_valid_ident(st->tool)) { free(copy); return 1; }
            } else {
                st->kind = STEP_FETCH;
                if(!is_valid_ident(target)){free(copy);return 1;}
                snprintf(st->source, MAX_IDENT, "%s", target);
                if (!is_valid_ident(st->source)) { free(copy); return 1; }
            }
            if (!parse_projection_and_directives(st, mods, line_no)) { free(copy); return 4; }
            ast->step_count++;
            continue;
        }

        if (strncmp(line, "compute ", 8) == 0) {
            if (ast->step_count >= MAX_STEPS) { fprintf(stderr, "[VAYU-E001] Line %d: Too many steps\n", line_no); free(copy); return 1; }
            char *eq = strchr(line + 8, '=');
            if (!eq) { fprintf(stderr, "[VAYU-E001] Line %d: Invalid compute\n", line_no); free(copy); return 1; }
            *eq = '\0';
            char *lhs = trim_inplace(line + 8), *rhs = trim_inplace(eq + 1);
            char vname[MAX_IDENT] = {0}, tannot[32] = {0};
            char *col = strchr(lhs, ':');
            if (col) {
                *col = '\0';
                if(!is_valid_ident(trim_inplace(lhs)) || strlen(trim_inplace(col+1))>=sizeof(tannot)){free(copy);return 1;}
                snprintf(vname, sizeof(vname), "%s", trim_inplace(lhs));
                snprintf(tannot, sizeof(tannot), "%s", trim_inplace(col + 1));
                if (strcmp(tannot, "int") != 0 && strcmp(tannot, "bool") != 0 && strcmp(tannot, "str") != 0) {
                    fprintf(stderr, "[VAYU-E001] Line %d: Unsupported type '%s'\n", line_no, tannot); free(copy); return 1;
                }
            } else {
                if(!is_valid_ident(lhs)){free(copy);return 1;}
                snprintf(vname, sizeof(vname), "%s", lhs);
            }
            if (!is_valid_ident(vname)) { fprintf(stderr, "[VAYU-E001] Line %d: Invalid compute var\n", line_no); free(copy); return 1; }
            for (int k = 0; k < ast->step_count; k++)
                if (strcmp(ast->steps[k].var, vname) == 0) { fprintf(stderr, "[VAYU-E001] Line %d: Duplicate step '%s'\n", line_no, vname); free(copy); return 1; }

            StepDecl *st = &ast->steps[ast->step_count];
            memset(st, 0, sizeof(*st));
            st->kind = STEP_COMPUTE; st->coalesced_with = -1; st->line = line_no;
            snprintf(st->var, MAX_IDENT, "%s", vname);
            snprintf(st->type_annot, sizeof(st->type_annot), "%s", tannot);

            char *vkw = NULL; bool quoted = false;
            for (char *q = rhs; *q; ++q) {
                if (quoted && *q == '\\' && q[1]) { ++q; continue; }
                if (*q == '"') quoted = !quoted;
                if (!quoted && (strncmp(q, " verify ", 8) == 0 || strncmp(q, " verify(", 8) == 0)) { vkw = q; break; }
            }
            if (vkw) {
                char *vexpr = trim_inplace(vkw + (vkw[7] == '(' ? 7 : 8));
                *vkw = '\0';
                if (!*vexpr) { fprintf(stderr, "[VAYU-E001] Line %d: Empty verify clause\n", line_no); free(copy); return 1; }
                snprintf(st->verify_expr, MAX_EXPR, "%s", vexpr);
                st->has_verify = true;
            }
            char *ce = trim_inplace(rhs);
            if (!*ce) { fprintf(stderr, "[VAYU-E001] Line %d: Empty compute expression\n", line_no); free(copy); return 1; }
            snprintf(st->expr, MAX_EXPR, "%s", ce);
            ast->step_count++;
            continue;
        }

        if (strncmp(line, "reason ", 7) == 0) {
            if (ast->step_count >= MAX_STEPS) { free(copy); return 1; }
            char *eq = strchr(line + 7, '=');
            if (!eq) { free(copy); return 1; }
            *eq = '\0';
            char *vname = trim_inplace(line + 7), *rhs = trim_inplace(eq + 1);
            if (!is_valid_ident(vname)) { free(copy); return 1; }
            StepDecl *st = &ast->steps[ast->step_count];
            memset(st, 0, sizeof(*st));
            st->kind = STEP_REASON; st->coalesced_with = -1; st->line = line_no; st->tier_conf_threshold = 80;
            snprintf(st->var, MAX_IDENT, "%s", vname);
            char *mods = NULL; bool quoted = false;
            for (char *q = rhs; *q; ++q) {
                if (quoted && *q == '\\' && q[1]) { ++q; continue; }
                if (*q == '"') quoted = !quoted;
                else if (!quoted && *q == '@') { mods = q; break; }
            }
            bool tier_seen = false, endpoint_seen = false;
            if (mods) {
                char rest[MAX_EXPR]; snprintf(rest, sizeof(rest), "%s", mods);
                *mods = '\0'; char *q = trim_inplace(rest);
                while (*q) {
                    char *lp = strchr(q, '('), *rp = lp ? strchr(lp + 1, ')') : NULL;
                    if (!lp || !rp) { free(copy); return 1; }
                    *lp = '\0'; *rp = '\0';
                    char *kind = trim_inplace(q), *arg = trim_inplace(lp + 1);
                    if (strcmp(kind, "@endpoint") == 0) {
                        if (endpoint_seen || !is_valid_ident(arg)) { free(copy); return 1; }
                        endpoint_seen = true; snprintf(st->source, MAX_IDENT, "%s", arg);
                    } else if (strcmp(kind, "@tier") == 0) {
                        if (tier_seen) { free(copy); return 1; } tier_seen = true;
                        if (strcmp(arg, "remote") == 0) st->tier_conf_threshold = 101;
                        else {
                            char *comma = strchr(arg, ','); int n = 80;
                            if (comma) { *comma = '\0'; if (!parse_nonneg_int(trim_inplace(comma+1), &n) || n > 100) { free(copy); return 1; } }
                            if (strcmp(trim_inplace(arg), "local_first") != 0) { free(copy); return 1; }
                            st->tier_conf_threshold = n;
                        }
                    } else { free(copy); return 1; }
                    q = trim_inplace(rp + 1);
                }
            }
            if (st->tier_conf_threshold == 101 && !endpoint_seen) { free(copy); return 1; }
            snprintf(st->expr, MAX_EXPR, "%s", trim_inplace(rhs));
            st->reason_local_conf = strstr(st->expr, "ambiguous") ? 72 : 96;
            ast->step_count++;
            continue;
        }

        if (strncmp(line, "invariant ", 10) == 0) {
            if (ast->invariant_count >= MAX_INVAR) { fprintf(stderr, "[VAYU-E001] Line %d: Exceeded max invariants (%d)\n", line_no, MAX_INVAR); free(copy); return 1; }
            char *col = strchr(line + 10, ':');
            if (!col) { fprintf(stderr, "[VAYU-E001] Line %d: Invalid invariant\n", line_no); free(copy); return 1; }
            *col = '\0';
            char *iname = trim_inplace(line + 10), *iexpr = trim_inplace(col + 1);
            if (!is_valid_ident(iname) || !*iexpr) { fprintf(stderr, "[VAYU-E001] Line %d: Invalid invariant name/expr\n", line_no); free(copy); return 1; }
            for (int d = 0; d < ast->invariant_count; d++) {
                if (strcmp(ast->invariants[d].name, iname) == 0) { fprintf(stderr, "[VAYU-E001] Line %d: Duplicate invariant '%s'\n", line_no, iname); free(copy); return 1; }
            }
            snprintf(ast->invariants[ast->invariant_count].name, MAX_IDENT, "%s", iname);
            snprintf(ast->invariants[ast->invariant_count].expr, MAX_EXPR, "%s", iexpr);
            ast->invariants[ast->invariant_count].line = line_no;
            ast->invariant_count++;
            continue;
        }

        if (strncmp(line, "sync ", 5) == 0) {
            if (ast->sync_count >= MAX_SYNCS) { free(copy); return 1; }
            char *arrow = strstr(line + 5, "->");
            if (!arrow) { free(copy); return 1; }
            *arrow = '\0';
            char *pvar = trim_inplace(line + 5), *rhs = trim_inplace(arrow + 2);
            bool delta = false;
            char *dp = strstr(rhs, "@delta");
            if (dp) { if(strcmp(trim_inplace(dp),"@delta")!=0){free(copy);return 1;} delta = true; *dp = '\0'; rhs = trim_inplace(rhs); }
            if (!is_valid_ident(pvar) || !is_valid_ident(rhs)) { free(copy); return 1; }
            snprintf(ast->syncs[ast->sync_count].payload_var, MAX_IDENT, "%s", pvar);
            snprintf(ast->syncs[ast->sync_count].target_source, MAX_IDENT, "%s", rhs);
            ast->syncs[ast->sync_count].delta_only = delta;
            ast->syncs[ast->sync_count].line = line_no;
            ast->sync_count++;
            continue;
        }

        if (strncmp(line, "pipe ", 5) == 0) {
            if (ast->pipe_count >= MAX_PIPES) { free(copy); return 1; }
            char *arrow = strstr(line + 5, "->");
            if (!arrow) { free(copy); return 1; }
            *arrow = '\0';
            char *fvar = trim_inplace(line + 5), *rhs = trim_inplace(arrow + 2);
            char *dot = strchr(rhs, '.');
            if (!dot) { free(copy); return 1; }
            *dot = '\0';
            char *tmcp = trim_inplace(rhs), *ttool = trim_inplace(dot + 1);
            char *lp = strchr(ttool, '('); if(lp){if(strcmp(trim_inplace(lp),"()")!=0){free(copy);return 1;}*lp='\0';}
            ttool = trim_inplace(ttool);
            if (!is_valid_ident(fvar) || !is_valid_ident(tmcp) || !is_valid_ident(ttool)) { free(copy); return 1; }
            snprintf(ast->pipes[ast->pipe_count].from_var, MAX_IDENT, "%s", fvar);
            snprintf(ast->pipes[ast->pipe_count].target_mcp, MAX_IDENT, "%s", tmcp);
            snprintf(ast->pipes[ast->pipe_count].target_tool, MAX_IDENT, "%s", ttool);
            ast->pipes[ast->pipe_count].line = line_no;
            ast->pipe_count++;
            continue;
        }

        if (strncmp(line, "emit ", 5) == 0) {
            char *ev = trim_inplace(line + 5);
            if (!is_valid_ident(ev) || ast->has_emit) { fprintf(stderr, "[VAYU-E001] Line %d: Invalid or duplicate emit\n", line_no); free(copy); return 1; }
            snprintf(ast->emit_var, MAX_IDENT, "%s", ev);
            ast->has_emit = true;
            continue;
        }

        fprintf(stderr, "[VAYU-E001] Line %d: Unrecognized statement '%s'\n", line_no, line);
        free(copy); return 1;
    }

    free(copy);
    if (in_flow || in_budget || !flow_closed || !ast->name[0]) {
        fprintf(stderr, "[VAYU-E001] Unclosed or missing flow block\n");
        return 1;
    }
    return 0;
}

static bool is_allowed(const FlowAST *ast, const char *kind, const char *target) {
    for (int i = 0; i < ast->allow_count; i++)
        if (strcmp(ast->allows[i].kind, kind) == 0 && strcmp(ast->allows[i].target, target) == 0) return true;
    return false;
}

static int find_step(const FlowAST *ast, const char *var) {
    for (int i = 0; i < ast->step_count; i++) if (strcmp(ast->steps[i].var, var) == 0) return i;
    return -1;
}

static int verify_expr_symbols(FlowAST *ast, const char *expr, int max_step_idx, int allow_self_idx) {
    char ebuf[128] = {0};
    if (!eval_expr(expr, NULL, true, NULL, ebuf, sizeof(ebuf))) {
        fprintf(stderr, "[VAYU-E004] Invalid expression syntax '%s': %s\n", expr, ebuf);
        return 4;
    }
    const char *p = expr;
    while (*p) {
        if (*p == '"') { p++; while (*p && *p != '"') { if (*p == '\\' && p[1]) p++; p++; } if (*p) p++; continue; }
        if (isalpha((unsigned char)*p) || *p == '_') {
            char tok[128] = {0}; int k = 0;
            while ((isalnum((unsigned char)*p) || *p == '_' || *p == '.') && k + 1 < (int)sizeof(tok)) tok[k++] = *p++;
            if (strcmp(tok, "true") == 0 || strcmp(tok, "false") == 0) continue;
            char *dot = strchr(tok, '.');
            if (dot) {
                *dot = '\0';
                const char *v = tok, *f = dot + 1;
                int idx = find_step(ast, v);
                if (idx < 0 || (max_step_idx >= -1 && idx > max_step_idx && idx != allow_self_idx)) {
                    fprintf(stderr, "[VAYU-E002] Undefined or forward-referenced symbol '%s.%s'\n", v, f);
                    return 2;
                }
                int src_idx = (ast->steps[idx].coalesced_with != -1) ? ast->steps[idx].coalesced_with : idx;
                bool found = false;
                for (int fi = 0; fi < ast->steps[idx].field_count; fi++) {
                    if (strcmp(ast->steps[idx].fields[fi], f) == 0) {
                        ast->steps[idx].field_used[fi] = true;
                        ast->steps[src_idx].field_used[fi] = true;
                        found = true; break;
                    }
                }
                if (!found) { fprintf(stderr, "[VAYU-E006] Unprojected field '%s.%s'\n", v, f); return 6; }
            } else {
                int idx = find_step(ast, tok);
                if (idx < 0 || (max_step_idx >= -1 && idx > max_step_idx && idx != allow_self_idx)) {
                    fprintf(stderr, "[VAYU-E002] Undefined or forward-referenced variable '%s'\n", tok);
                    return 2;
                }
                if (ast->steps[idx].kind == STEP_FETCH || ast->steps[idx].kind == STEP_MCP_CALL) {
                    fprintf(stderr, "[VAYU-E002] Record '%s' requires field access (e.g. %s.field)\n", tok, tok);
                    return 2;
                }
            }
        } else p++;
    }
    return 0;
}

static int static_verify(FlowAST *ast, StaticReport *rep) {
    memset(rep, 0, sizeof(*rep));
    for (int i = 0; i < ast->source_count; i++) {
        if (!is_allowed(ast, "net", ast->sources[i].host)) { fprintf(stderr, "[VAYU-E008] Host '%s' not allowed\n", ast->sources[i].host); return 8; }
    }
    for (int i = 0; i < ast->mcp_count; i++) {
        if (!is_allowed(ast, "mcp", ast->mcps[i].name)) { fprintf(stderr, "[VAYU-E013] MCP '%s' not allowed\n", ast->mcps[i].name); return 13; }
    }
    for (int i = 0; i < ast->step_count; i++) {
        StepDecl *st = &ast->steps[i];
        if (st->kind != STEP_FETCH && st->kind != STEP_MCP_CALL) continue;
        if (st->kind == STEP_FETCH && !find_source(ast, st->source)) return 2;
        if (st->kind == STEP_MCP_CALL && !find_mcp(ast, st->source)) return 2;
        if (st->field_count == 0) { fprintf(stderr, "[VAYU-E005] Missing projection on '%s'\n", st->var); return 5; }
        bool merged = false;
        /* S08 FIX: ONLY coalesce read-only STEP_FETCH (GET) — NEVER coalesce MCP calls which may have side effects! */
        if (st->kind == STEP_FETCH) {
            for (int j = 0; j < i; j++) {
                StepDecl *prev = &ast->steps[j];
                if (prev->kind != STEP_FETCH || prev->coalesced_with != -1) continue;
                if (strcmp(prev->source, st->source) == 0 &&
                    strcmp(prev->params, st->params) == 0 && prev->field_count == st->field_count &&
                    prev->cache_ttl_ms == st->cache_ttl_ms && prev->retry_count == st->retry_count) {
                    bool same = true;
                    for (int k = 0; k < prev->field_count; k++)
                        if (strcmp(prev->fields[k], st->fields[k]) != 0) { same = false; break; }
                    if (same) { st->coalesced_with = j; rep->coalesced_count++; merged = true; break; }
                }
            }
        }
        if (!merged) {
            if (st->kind == STEP_FETCH) rep->unique_fetch_calls++; else rep->unique_mcp_calls++;
            rep->total_projected_fields += st->field_count;
        }
    }

    if(ast->emit_var[0]) {
        int idx=find_step(ast,ast->emit_var);if(idx<0)return 2;
        int root=ast->steps[idx].coalesced_with>=0?ast->steps[idx].coalesced_with:idx;
        for(int f=0;f<ast->steps[idx].field_count;f++){ast->steps[idx].field_used[f]=true;ast->steps[root].field_used[f]=true;}
    }

    for (int i = 0; i < ast->pipe_count; i++) {
        if (!find_mcp(ast, ast->pipes[i].target_mcp)) return 2;
        int idx = find_step(ast, ast->pipes[i].from_var);
        if (idx < 0) return 2;
        int src_idx = (ast->steps[idx].coalesced_with != -1) ? ast->steps[idx].coalesced_with : idx;
        for (int f = 0; f < ast->steps[idx].field_count; f++) {
            ast->steps[idx].field_used[f] = true;
            ast->steps[src_idx].field_used[f] = true;
        }
        rep->pipe_calls++;
    }
    for (int i = 0; i < ast->sync_count; i++) {
        if (!find_source(ast, ast->syncs[i].target_source)) return 2;
        int idx=find_step(ast,ast->syncs[i].payload_var);
        if(idx<0)return 2;
        int root=ast->steps[idx].coalesced_with>=0?ast->steps[idx].coalesced_with:idx;
        for(int f=0;f<ast->steps[idx].field_count;f++){ast->steps[idx].field_used[f]=true;ast->steps[root].field_used[f]=true;}
        rep->sync_calls++;
    }

    for (int i = 0; i < ast->step_count; i++) {
        StepDecl *st = &ast->steps[i];
        if (st->kind == STEP_COMPUTE) {
            int rc = verify_expr_symbols(ast, st->expr, i - 1, -1);
            if (rc != 0) return rc;
            if (st->has_verify) {
                rc = verify_expr_symbols(ast, st->verify_expr, i, i);
                if (rc != 0) return rc;
            }
        } else if (st->kind == STEP_REASON) {
            if (st->source[0] && !find_source(ast, st->source)) {
                fprintf(stderr, "[VAYU-E002] Undeclared reason endpoint source '%s'\n", st->source);
                return 2;
            }
            int rc = verify_expr_symbols(ast, st->expr, i - 1, -1);
            if (rc != 0) return rc;
        }
    }
    for (int i = 0; i < ast->invariant_count; i++) {
        int rc = verify_expr_symbols(ast, ast->invariants[i].expr, -2, -1);
        if (rc != 0) return rc;
    }

    for (int i = 0; i < ast->step_count; i++) {
        StepDecl *st = &ast->steps[i];
        if ((st->kind != STEP_FETCH && st->kind != STEP_MCP_CALL) || st->coalesced_with != -1) continue;
        for (int f = 0; f < st->field_count; f++)
            if (!st->field_used[f]) { fprintf(stderr, "[VAYU-E007] Dead field '%s.%s'\n", st->var, st->fields[f]); return 7; }
    }

    int total_calls = rep->unique_fetch_calls + rep->unique_mcp_calls + rep->sync_calls + rep->pipe_calls;
    rep->estimated_wire_bytes = (int64_t)(rep->unique_fetch_calls + rep->unique_mcp_calls) * 64LL +
                                (int64_t)rep->total_projected_fields * 32LL +
                                (int64_t)(rep->sync_calls + rep->pipe_calls) * 48LL;

    if (ast->budget.has_budget) {
        if (ast->budget.has_max_calls && total_calls > ast->budget.max_calls) {
            fprintf(stderr, "[VAYU-E009] Budget Violation: %d calls > max_calls (%d)\n", total_calls, ast->budget.max_calls);
            return 9;
        }
        if (ast->budget.has_max_wire && rep->estimated_wire_bytes > ast->budget.max_wire_bytes) {
            fprintf(stderr, "[VAYU-E010] Budget Violation: est %lldB > max_wire (%lldB)\n",
                    (long long)rep->estimated_wire_bytes, (long long)ast->budget.max_wire_bytes);
            return 10;
        }
    }
    return 0;
}

/* ============================================================================
 * 12. TRUE NATIVE AST-TO-C EXPRESSION COMPILER & SELF-CONTAINED AOT (R18, R19!)
 * ZERO embedded .vayu source text! ZERO runtime parser! ZERO external .c dependency!
 * ============================================================================ */

/* Embedded canonical part1_runtime.c bytes — injected by single-file assembler */
static const unsigned char VAYU_RUNTIME_COMP[] = {
0,35,100,101,102,105,110,101,32,0,95,80,79,83,73,88,95,67,0,95,83,79,85,82,
67,69,32,0,50,48,48,56,48,57,76,10,0,35,105,110,99,108,117,100,101,0,32,60,
99,116,121,112,101,46,4,104,62,18,8,101,114,114,110,111,65,18,11,102,99,110,116,108,
18,11,108,32,105,109,105,116,115,19,11,110,101,136,116,100,98,18,11,112,111,108,56,12,
128,112,116,104,114,101,97,100,20,11,160,115,105,103,110,97,40,12,115,76,0,196,111,111,
20,15,105,110,116,19,15,176,12,9,18,0,108,105,138,12,115,116,114,105,4,110,103,19,
11,97,114,112,97,47,3,41,16,81,13,121,115,47,102,105,108,195,24,28,21,1,115,111,
99,107,45,15,23,0,132,116,97,21,15,47,116,105,109,67,15,142,47,114,17,57,28,22,
1,119,97,105,66,12,113,62,15,117,110,105,218,0,19,2,226,20,86,0,65,89,85,95,
86,69,82,83,0,73,79,78,32,34,49,46,48,128,46,54,45,114,99,50,34,32,11,128,
69,78,71,73,78,69,32,32,0,0,48,46,51,34,10,47,42,32,62,61,0,15,0,15,
0,15,0,15,0,0,10,42,0,32,49,46,32,70,73,80,83,0,45,49,56,48,45,52,
32,83,0,72,65,45,50,53,54,32,40,0,83,73,78,71,76,69,32,69,0,88,65,67,
84,32,84,65,66,248,76,69,41,44,0,65,15,0,15,0,15,0,15,97,0,1,32,42,
47,10,80,17,237,0,32,1,225,16,117,99,116,32,123,10,117,1,35,32,56,95,116,32,
100,97,116,64,97,91,54,52,93,59,17,2,51,34,50,18,4,108,101,110,17,3,54,52,
113,17,0,98,105,116,16,6,34,2,203,17,101,4,91,56,53,0,125,32,83,104,97,65,
200,0,67,116,120,59,10,22,1,105,0,99,32,99,111,110,115,116,32,39,44,6,234,0,
32,0,95,75,102,1,32,61,1,123,0,48,120,52,50,56,97,50,0,102,57,56,44,48,
120,55,49,64,51,55,52,52,57,49,10,0,98,128,53,99,48,102,98,99,102,10,0,0,
101,57,98,53,100,98,97,53,1,10,0,51,57,53,54,99,50,53,2,98,10,0,53,57,
102,49,49,49,2,102,43,1,57,50,51,102,56,50,4,97,52,10,0,97,98,49,99,53,
16,101,100,53,44,88,0,100,56,48,8,55,97,97,88,2,49,50,56,51,8,53,98,48,
44,1,50,52,51,49,16,56,53,98,101,66,1,53,48,99,16,55,100,99,51,121,1,50,
98,101,8,53,100,55,66,1,56,48,100,101,8,98,49,102,32,1,57,98,100,99,16,48,
54,97,55,10,0,99,49,57,24,98,102,49,32,0,88,0,101,52,57,16,98,54,57,99,
77,1,101,102,98,32,101,52,55,56,54,10,0,48,102,9,35,0,100,99,10,1,50,52,
48,99,16,97,49,99,99,10,1,100,101,57,8,50,99,54,199,1,52,97,55,52,16,56,
52,97,97,121,1,99,98,48,22,97,44,0,121,1,54,251,0,56,100,97,1,88,1,57,
56,51,101,53,49,53,2,50,200,1,56,51,49,99,54,54,2,100,10,17,48,48,51,50,
55,99,1,199,1,98,102,53,57,55,102,99,129,144,2,54,101,48,48,98,102,188,1,128,
100,53,97,55,57,49,52,21,1,128,48,54,99,97,54,51,53,154,1,0,49,52,50,57,
50,57,54,55,1,88,1,50,55,98,55,48,97,56,1,66,17,50,101,49,98,50,49,51,
73,77,1,52,100,153,0,100,102,133,1,53,20,51,51,247,0,49,77,1,54,53,48,16,
97,55,51,53,10,17,55,54,54,16,97,48,97,98,110,17,56,49,99,16,50,99,57,50,
21,18,50,55,50,12,50,99,76,0,88,0,97,50,98,102,8,101,56,97,111,1,97,56,
49,97,8,54,54,52,44,1,99,50,52,98,6,56,113,0,10,1,55,54,99,53,49,138,
97,166,2,49,63,0,56,49,57,10,1,64,54,57,57,48,54,50,99,1,102,160,52,48,
101,51,53,154,2,49,107,16,12,97,48,54,0,88,0,49,57,97,52,136,99,49,49,77,
17,49,101,51,68,0,138,48,177,1,50,65,16,55,55,52,177,1,128,51,52,98,48,98,
99,98,21,35,32,49,99,48,99,98,99,1,52,101,32,100,56,97,97,52,99,18,98,57,
16,99,99,97,52,121,17,54,56,50,120,101,54,102,43,16,88,0,65,0,44,32,101,129,
200,1,55,56,97,53,54,51,155,18,128,56,52,99,56,55,56,49,255,18,32,99,99,55,
48,50,110,2,57,48,32,98,101,102,102,102,77,1,97,52,26,53,91,16,101,221,1,19,
0,57,97,51,2,102,132,19,55,49,55,56,102,50,196,10,125,240,38,105,110,108,71,65,
241,38,128,114,111,116,114,51,50,40,15,6,4,120,44,27,7,110,41,32,123,32,0,114,
101,116,117,114,110,32,40,80,120,32,62,62,17,1,124,10,1,60,128,60,32,40,51,50,
32,45,16,0,16,41,59,32,125,92,5,118,111,105,8,100,32,115,100,50,95,116,114,97,
128,110,115,102,111,114,109,40,117,54,112,32,42,99,116,95,0,115,55,213,54,93,155,105,
0,178,55,109,229,51,60,0,32,40,19,0,132,32,105,138,48,48,44,32,106,6,1,2,
59,13,0,60,32,49,54,59,32,8,43,43,105,19,1,43,61,32,52,160,41,10,109,91,
105,176,49,40,200,6,146,41,87,2,106,93,170,1,50,52,182,2,201,27,13,43,49,29,
2,49,54,29,15,29,1,218,50,29,2,56,28,1,17,4,51,148,13,134,1,153,142,1,
54,52,142,2,196,10,115,48,32,0,3,93,20,157,0,45,49,53,93,44,32,80,55,41,
32,94,20,14,49,99,0,94,166,32,15,5,102,17,51,41,192,73,49,72,11,238,50,50,
1,72,13,20,2,57,71,6,187,0,70,0,28,49,48,71,0,25,20,93,2,54,93,32,
170,43,152,1,43,14,2,55,13,2,49,24,80,73,108,7,97,61,162,16,45,62,52,83,
48,213,84,0,98,16,9,49,16,0,99,16,9,118,1,174,100,16,9,34,17,76,6,101,
25,9,52,42,0,86,102,16,9,250,1,103,16,9,54,16,0,104,61,16,9,55,4,46,
110,31,185,86,37,24,101,44,78,32,211,16,31,22,14,0,49,49,15,11,50,18,53,97,
25,99,104,58,33,101,32,38,132,32,102,65,18,40,126,101,41,12,0,106,103,35,9,116,
95,1,104,48,16,104,0,43,191,49,1,9,0,44,101,96,16,81,18,251,9,83,254,24,
78,97,112,0,127,8,14,0,49,51,15,11,50,146,50,107,9,109,97,234,33,40,97,131,
0,214,98,144,2,9,1,99,9,2,98,9,2,151,9,14,50,42,0,108,0,128,0,97,
106,59,10,33,201,1,103,59,32,103,6,0,102,59,132,32,102,6,0,101,59,32,101,6,
0,42,100,33,0,116,235,16,100,11,0,99,59,132,32,99,6,0,98,59,32,98,6,0,
112,97,59,32,97,6,0,224,0,33,0,50,51,13,33,2,42,43,61,32,0,3,42,43,
61,51,57,0,4,42,43,61,82,1,5,41,43,61,116,100,59,71,9,52,17,0,137,0,
254,26,43,102,61,162,0,255,26,43,61,187,0,0,42,43,12,61,104,145,1,95,79,95,
104,101,120,2,40,73,75,42,98,117,102,44,32,112,115,105,122,101,12,0,4,128,171,32,
104,64,97,114,32,111,117,116,44,1,91,188,54,53,101,66,141,71,104,0,163,2,46,69,
132,191,96,35,16,1,68,131,15,2,32,2,11,21,61,171,80,128,97,48,57,101,54,54,
55,40,3,3,18,21,24,0,98,98,54,55,97,101,84,56,53,24,9,50,24,1,51,10,
112,102,40,51,55,50,24,9,51,24,1,97,53,64,52,102,102,53,51,97,99,9,52,1,
24,1,53,49,48,101,53,50,55,11,29,19,24,4,53,24,1,57,98,48,53,88,54,56,
56,108,19,24,4,54,24,1,49,192,102,56,51,100,57,97,151,19,24,4,194,55,74,2,
98,101,48,99,217,96,72,52,95,28,20,75,56,44,145,76,53,11,21,91,20,24,43,14,
43,61,65,89,16,222,34,105,102,32,40,221,49,26,61,140,48,37,97,244,94,38,234,83,
43,4,103,36,96,87,24,178,80,53,49,15,20,123,26,125,207,138,73,164,1,33,8,170,
23,91,105,148,3,11,145,17,146,15,60,32,53,252,48,123,32,119,94,104,242,176,58,64,
16,4,60,15,48,112,2,101,248,108,115,101,45,11,208,1,45,15,45,1,228,15,129,228,
13,109,101,109,115,101,116,143,6,126,44,182,97,125,0,104,1,255,11,109,98,176,161,41,
129,187,9,42,32,56,85,76,76,244,72,170,107,23,19,107,150,0,56,166,17,107,154,8,
180,54,51,127,112,107,245,98,1,52,41,120,2,179,100,4,255,80,40,107,81,1,161,112,
10,185,15,71,185,12,114,15,114,8,115,110,112,108,208,116,28,102,40,74,52,40,64,89,
2,44,32,57,0,44,32,34,37,48,56,120,34,115,75,3,120,35,107,93,79,0,117,54,
72,178,39,248,92,48,39,199,49,170,207,0,15,0,15,0,15,1,170,199,50,46,32,76,
73,77,73,128,84,83,44,32,65,83,84,29,80,32,84,89,80,69,68,39,208,76,85,0,
69,32,77,79,68,69,76,32,32,40,82,49,48,58,12,112,50,52,96,66,32,83,84,82,
196,192,44,0,78,128,79,32,83,73,76,69,78,200,192,192,82,85,78,67,65,84,113,208,
205,207,31,0,15,0,15,0,15,205,201,184,213,77,65,88,152,95,73,68,111,1,0,0,
54,52,23,10,251,148,0,21,1,32,21,49,24,10,197,0,28,3,188,1,49,25,10,69,
88,80,51,3,50,13,65,76,72,76,79,87,24,1,49,54,99,11,79,32,85,82,67,69,
83,23,14,77,67,70,80,20,0,47,15,83,84,69,24,3,51,193,95,11,70,73,69,76,
68,24,1,47,12,48,73,78,86,65,145,2,71,13,89,78,198,67,71,2,23,12,80,73,
80,141,1,23,14,8,69,78,86,246,0,82,83,32,54,12,48,48,10,238,208,83,107,105,
110,100,14,91,203,128,64,64,14,1,116,97,114,103,24,101,116,91,67,208,17,0,125,32,
65,0,108,108,111,119,82,117,108,101,2,59,73,239,98,111,111,108,32,104,64,97,115,95,
98,117,100,51,0,59,1,16,7,109,97,120,95,119,105,114,131,52,0,18,10,99,97,108,
108,115,19,12,28,114,116,56,0,110,229,55,5,95,98,121,124,116,101,41,0,65,49,56,
8,38,9,55,0,95,226,109,19,0,125,32,66,125,2,163,15,226,7,96,110,97,109,101,
91,50,38,233,5,117,28,114,108,20,2,18,32,18,5,104,111,115,1,250,7,83,111,117,
114,99,101,68,120,101,99,108,87,15,87,15,87,7,22,66,112,12,111,114,73,0,85,22,
99,111,109,109,62,97,103,16,111,7,218,1,59,193,105,1,77,99,194,112,102,11,101,110,
117,109,100,0,53,33,64,95,70,69,84,67,72,29,177,44,1,15,3,67,79,77,80,85,
84,69,205,17,0,50,17,4,116,32,95,67,169,32,18,0,2,51,18,4,82,69,65,83,
79,78,133,16,0,52,200,1,116,101,112,75,229,16,59,95,14,16,49,73,67,48,92,2,
12,1,66,79,62,79,69,1,88,0,43,53,82,0,65,0,86,97,62,108,64,11,3,38,
25,4,69,34,160,23,105,95,108,118,97,206,0,232,18,98,11,3,6,18,115,223,11,1,
4,18,95,4,4,112,93,2,117,187,31,64,112,25,158,34,101,121,145,19,106,1,117,101,
32,1,76,2,125,32,69,110,118,69,110,40,116,114,121,54,15,10,26,5,32,105,62,116,
63,96,109,2,6,53,115,113,119,16,99,111,188,117,110,117,32,121,2,45,0,67,15,10,
50,21,227,215,4,137,2,118,97,114,236,25,20,3,57,1,0,95,97,110,110,111,116,91,
51,190,50,94,4,214,18,240,4,67,34,54,15,116,25,16,225,21,15,112,97,114,97,177,
4,27,19,21,2,96,102,105,101,108,100,21,3,46,67,93,135,57,10,100,18,35,2,95,
117,115,101,98,35,31,39,4,142,3,27,3,243,4,161,21,99,97,99,82,104,187,128,116,
108,68,49,32,72,96,83,0,49,51,32,70,73,88,58,32,16,102,117,108,108,157,33,54,
52,32,128,109,105,108,108,105,115,101,23,160,0,100,32,112,114,101,99,105,115,52,105,111,
86,112,47,86,2,201,224,114,121,135,86,8,85,16,117,112,115,99,101,100,194,48,198,116,
103,160,188,2,101,120,112,53,19,98,81,1,209,5,118,101,114,105,102,121,95,15,27,13,
23,70,31,3,85,3,116,105,101,114,1,101,0,110,102,95,116,104,114,101,48,115,104,111,
108,103,35,127,0,97,115,224,111,110,95,108,111,28,64,32,2,208,17,63,183,17,177,63,
177,63,177,59,136,12,155,58,73,110,97,247,16,105,97,110,116,86,15,86,7,112,192,97,
121,108,111,97,100,221,32,34,42,21,81,89,95,10,47,32,240,2,100,101,108,128,116,97,
95,111,110,108,121,120,11,48,83,121,110,99,115,15,115,7,102,114,140,111,109,112,15,112,
8,109,99,112,27,15,199,27,4,127,45,121,10,80,105,112,246,79,146,56,155,68,29,234,
41,95,27,147,30,193,59,10,60,102,242,32,191,80,111,119,195,35,82,114,113,4,22,2,
255,67,37,199,87,32,176,80,99,130,87,94,4,28,52,125,115,239,68,4,120,4,69,4,
75,84,32,253,0,44,3,146,113,223,41,4,19,0,38,5,40,37,218,0,101,40,4,163,
114,255,83,5,21,0,42,5,1,42,29,0,13,4,52,3,168,114,207,52,4,26,6,100,
6,194,20,32,115,8,0,100,4,159,192,113,100,5,21,0,42,5,115,21,32,112,8,0,
63,42,3,211,114,42,4,21,1,42,5,178,35,109,105,222,116,253,29,64,55,29,1,14,
49,70,94,16,199,144,3,200,31,65,50,117,110,105,113,117,101,64,95,102,101,116,99,104,
98,115,44,223,19,5,41,18,17,3,214,55,127,2,44,187,64,94,176,0,95,112,114,111,
106,101,99,116,127,22,0,159,67,42,224,206,2,52,3,175,3,181,123,101,240,115,116,105,
109,209,160,31,65,226,119,179,49,233,141,225,82,101,50,113,59,211,175,0,15,0,15,3,
0,15,211,168,51,46,32,83,65,70,0,69,32,85,84,73,76,73,84,4,73,69,174,160,
67,72,69,67,75,1,215,160,65,82,73,84,72,77,69,8,84,73,67,234,160,82,69,85,
83,64,65,66,76,69,32,74,58,113,83,0,69,82,73,65,76,73,90,69,250,82,241,161,
50,204,175,0,15,0,15,0,15,204,169,161,134,244,100,111,117,98,243,32,110,9,48,120,
109,115,40,148,241,61,225,169,20,50,16,101,64,115,112,101,99,32,116,43,16,99,25,236,
64,107,95,25,48,21,1,40,67,76,0,79,67,75,95,77,79,78,79,0,84,79,78,73,
67,44,32,38,12,116,115,42,192,151,80,117,114,110,32,2,40,86,3,41,116,115,46,116,
118,6,95,196,80,98,192,49,48,48,48,46,22,48,111,192,28,11,110,29,1,47,32,49,
220,101,54,84,193,149,4,181,21,119,196,16,151,15,7,151,15,151,13,129,128,76,84,73,
77,69,191,150,13,168,213,151,13,190,128,151,0,29,5,40,153,11,31,31,0,34,1,70,
0,159,6,241,213,32,102,110,128,118,49,97,95,54,52,40,3,96,102,115,133,96,29,49,
42,115,170,1,34,6,104,1,225,129,52,54,57,53,57,56,49,0,48,51,57,51,52,54,
54,53,240,54,48,51,55,29,226,171,228,50,2,41,0,2,94,0,225,110,115,105,103,110,
101,74,100,76,2,41,26,0,43,43,116,224,104,4,32,42,70,0,48,57,57,53,49,128,
49,54,50,56,50,49,49,63,1,7,139,224,218,4,242,96,125,10,35,105,102,2,110,104,
49,86,65,89,85,95,65,108,79,84,174,146,25,208,68,183,5,159,3,116,0,114,105,109,
95,105,110,112,108,48,97,99,101,40,178,8,140,6,32,38,192,38,32,105,115,115,112,31,
1,143,12,147,41,0,68,224,43,43,135,224,105,122,195,112,238,32,240,243,152,16,8,0,
40,107,17,69,4,183,226,76,32,48,74,15,74,6,115,91,35,1,45,136,32,49,93,82,
1,91,45,45,14,0,7,96,231,215,4,164,49,10,35,101,110,100,28,105,102,28,39,43,
97,191,99,99,104,107,208,95,97,100,100,186,21,32,166,240,10,5,50,98,10,7,42,114,
94,17,81,4,33,95,65,50,192,105,108,116,105,110,57,1,95,106,111,239,112,102,169,64,
40,58,0,50,0,114,199,224,242,105,15,105,2,115,117,98,105,15,105,15,31,105,15,57,
1,105,15,105,15,105,6,109,117,108,127,105,15,105,15,105,15,57,1,105,15,105,15,105,
6,110,12,101,103,105,15,94,4,10,105,102,32,52,40,97,122,64,32,168,176,22,0,77,
73,132,78,41,114,5,102,97,108,115,104,160,196,42,114,177,16,45,97,59,22,5,160,48,
199,21,0,109,15,109,4,100,105,118,109,15,215,15,133,120,2,98,120,1,48,32,124,124,
131,13,51,83,33,28,2,45,49,57,32,143,15,32,97,221,182,48,98,146,15,146,15,106,
18,111,62,47,146,15,239,146,15,146,15,146,15,146,9,37,146,15,146,5,139,2,36,101,
110,145,65,116,40,22,195,32,42,127,15,0,255,97,86,71,140,192,26,208,135,195,144,1,
102,164,111,114,179,66,32,105,95,0,48,170,112,36,32,60,68,1,45,62,170,115,32,105,
135,56,64,183,4,158,48,99,109,112,40,29,2,177,152,195,105,93,46,79,2,4,0,41,
212,2,111,77,33,31,11,236,192,88,0,118,180,11,72,32,125,99,82,2,105,7,32,62,
61,238,250,255,13,115,232,110,112,114,166,0,102,126,9,61,7,135,4,21,77,65,111,34,
10,48,25,2,41,44,32,144,34,37,115,34,168,3,59,10,66,15,255,66,2,170,5,31,
3,20,2,162,65,109,31,4,82,83,18,255,72,19,101,17,59,97,191,84,123,31,123,23,
114,31,114,31,223,114,17,112,31,112,31,112,19,158,4,38,118,30,185,6,154,78,36,98,
125,151,129,154,0,105,100,192,128,4,32,111,188,32,85,84,70,45,56,44,32,115,227,128,
251,161,101,52,144,110,99,10,101,232,48,101,21,145,105,110,103,32,153,1,65,108,111,8,
0,24,0,111,100,17,0,8,115,32,97,71,208,115,117,114,114,100,111,103,69,0,115,46,
3,136,201,84,117,136,116,102,56,29,144,100,116,104,13,20,177,174,90,32,42,112,214,98,
19,10,99,6,16,46,112,169,16,103,144,244,0,99,13,16,48,120,90,56,217,7,49,37,
102,35,97,99,40,33,48,56,120,67,50,44,49,43,0,12,1,68,70,64,32,63,32,50,
32,58,28,5,69,171,48,98,28,4,69,28,1,51,28,7,70,28,9,84,70,52,28,0,
52,28,0,48,124,3,33,190,110,118,6,17,0,168,18,123,4,171,17,49,171,19,64,110,
59,32,43,43,105,21,53,112,31,110,16,178,4,210,49,14,2,178,96,120,66,70,223,74,
9,41,1,66,0,67,0,125,1,40,229,0,189,17,187,169,4,66,6,65,245,0,22,65,
29,5,68,29,6,189,81,1,57,81,0,29,8,200,3,59,6,57,59,11,227,217,0,59,
9,56,70,41,82,71,143,0,242,118,110,110,25,36,32,160,60,243,83,231,16,122,112,114,
16,101,117,115,97,212,145,82,70,67,224,45,56,50,53,57,83,163,146,32,25,33,102,115,
222,224,74,32,122,101,32,16,72,3,115,207,168,51,88,32,54,34,56,97,33,41,30,40,
157,66,118,106,238,225,137,176,97,90,176,73,3,242,139,114,230,99,48,48,10,2,100,115,
166,176,122,20,11,0,232,95,115,122,111,21,33,14,0,232,1,21,3,173,250,0,51,42,
78,54,3,107,93,50,10,39,0,208,91,107,43,43,19,130,34,18,128,212,18,95,154,47,
154,33,34,0,25,15,25,1,41,153,0,59,241,32,0,59,32,112,14,83,192,47,28,0,
190,36,143,126,16,104,0,162,1,11,3,92,92,39,187,5,250,107,32,160,50,134,33,210,
5,184,11,170,9,53,0,78,59,38,1,16,5,98,146,41,99,109,193,101,243,103,17,107,
7,92,98,95,15,95,15,95,15,95,11,236,39,98,27,16,91,15,102,91,15,91,15,91,
15,237,91,12,102,91,15,37,0,110,91,15,91,15,91,15,237,91,12,110,91,15,37,0,
114,91,15,91,15,91,15,237,91,12,114,91,15,37,0,116,91,15,91,15,91,15,109,91,
12,116,91,13,196,49,50,65,113,90,6,54,7,90,15,14,126,13,49,43,32,107,44,32,
2,55,227,96,92,92,117,37,48,52,206,120,232,96,37,183,37,0,41,99,244,96,80,0,
124,61,32,30,209,115,3,6,208,84,87,180,88,112,191,42,0,9,83,193,33,125,176,129,
5,99,176,107,133,13,20,109,101,101,240,121,131,7,112,44,32,238,110,38,160,106,2,37,
80,112,7,2,156,177,100,65,255,241,115,50,20,214,15,49,30,172,49,15,2,206,190,248,
143,236,108,32,214,48,153,240,95,247,96,251,240,103,65,207,140,119,161,113,137,113,202,50,
111,117,88,71,11,0,123,88,73,15,145,32,88,22,40,2,33,3,89,16,110,240,117,108,
108,34,218,0,197,140,55,1,118,112,12,107,105,22,112,27,32,86,65,76,95,63,205,144,
81,2,223,112,211,194,79,15,79,1,37,108,220,108,100,166,17,94,114,4,1,41,189,113,
190,1,231,104,231,250,198,131,100,41,110,35,32,65,3,253,1,193,123,15,95,66,79,79,
76,124,15,124,15,91,10,145,58,0,98,111,1,0,112,34,206,1,34,253,5,112,34,134,
18,231,0,130,15,130,15,67,103,214,95,125,152,1,115,93,1,117,2,122,5,252,226,107,
96,61,31,0,15,0,15,0,15,0,15,0,0,10,42,32,0,52,46,32,83,84,65,78,
68,32,65,82,68,83,45,172,225,76,73,8,65,78,84,19,0,82,73,67,84,5,182,99,
80,81,160,69,82,32,40,82,40,49,48,44,234,96,49,4,0,50,49,209,239,97,69,68,
41,65,0,70,221,16,232,103,56,92,117,88,0,0,167,32,32,145,49,54,1,239,135,32,
112,97,105,114,32,45,82,62,57,148,100,101,21,147,33,65,0,69,128,120,112,108,105,99,
105,116,61,149,253,6,113,102,9,114,56,17,51,144,22,18,19,240,236,17,26,101,66,152,
59,95,16,199,36,119,97,114,254,110,36,1,79,1,232,15,0,15,0,15,0,15,0,1,
97,133,113,116,121,112,101,212,241,135,0,117,60,99,116,34,32,119,121,186,96,67,50,111,
107,4,59,10,17,2,101,114,114,91,49,68,50,56,145,144,125,32,74,220,16,80,28,97,
114,241,112,117,64,168,3,118,111,105,0,100,32,106,112,95,119,115,40,49,29,7,32,42,
106,219,146,255,245,106,112,252,45,62,81,112,186,48,1,0,74,64,16,8,65,80,125,17,
13,114,17,14,29,97,14,2,131,177,119,216,116,48,32,104,101,120,90,33,17,114,32,99,
35,190,53,222,146,39,48,39,221,150,39,57,123,65,0,161,36,99,132,64,27,0,162,117,
41,1,97,119,41,8,229,97,109,165,48,248,16,34,0,47,0,97,214,39,11,84,48,3,
65,48,8,70,48,15,48,0,54,65,48,1,22,4,45,243,66,252,138,112,95,42,112,41,
17,95,191,0,52,247,139,44,32,242,117,216,0,51,50,38,225,42,48,97,130,16,5,198,
118,198,131,52,207,60,32,52,158,215,24,0,239,5,64,26,22,3,193,188,4,100,88,97,
103,93,84,1,240,40,118,32,60,67,0,53,160,45,96,109,4,124,41,100,181,1,131,1,
9,211,112,95,206,9,101,48,109,105,116,95,59,97,63,6,32,99,239,2,96,104,95,121,
69,14,4,42,72,96,180,20,236,18,71,56,178,10,0,168,161,49,48,70,0,0,85,61,
176,12,32,161,161,89,50,205,193,69,48,105,110,71,230,0,133,32,129,48,101,112,111,125,
0,115,191,229,33,198,82,64,18,184,10,105,4,241,178,55,91,1,245,124,3,42,139,97,
49,219,17,8,101,36,27,21,0,250,91,36,0,41,128,154,43,48,181,121,85,6,86,12,
47,21,130,86,15,86,15,86,3,40,209,192,48,85,195,137,17,6,17,62,32,54,41,189,
16,40,15,213,40,2,56,40,6,38,121,0,51,120,0,87,81,119,147,15,71,20,148,8,
51,148,15,148,15,107,10,69,249,148,9,49,50,149,15,149,13,191,6,156,9,50,15,119,
200,15,200,12,181,8,52,181,15,181,15,88,10,70,253,181,10,56,130,15,181,15,224,5,
182,15,51,15,233,15,255,50,15,50,15,233,15,93,63,44,79,79,117,103,91,99,63,223,
204,137,153,83,141,80,249,35,84,84,33,82,146,226,129,253,15,1,111,29,209,91,52,37,
134,24,1,250,80,82,3,122,111,15,6,41,50,128,223,96,124,48,200,96,39,216,92,34,
39,8,152,66,4,125,116,0,170,84,223,125,219,13,107,63,80,141,13,74,221,104,55,17,
19,10,246,41,50,3,198,52,104,39,183,200,15,200,15,200,14,96,67,111,110,116,114,96,
16,109,2,105,254,110,152,116,209,15,95,147,142,1,194,215,227,6,36,115,246,115,247,210,
156,8,33,18,0,151,15,89,15,43,1,251,61,2,90,0,117,4,19,63,87,55,19,78,
2,49,107,131,56,19,177,64,44,32,38,99,112,205,240,247,104,15,0,31,0,31,73,57,
84,43,192,194,1,179,144,151,252,15,206,20,190,177,53,123,82,112,97,172,96,7,171,0,
142,50,141,0,32,100,105,103,105,199,115,87,10,49,114,65,68,56,48,233,32,37,113,25,
131,68,68,66,131,68,67,0,72,105,103,146,104,75,152,109,117,82,0,98,101,184,176,144,
108,108,111,119,235,16,98,121,121,144,192,68,67,48,48,46,46,7,0,188,64,227,93,5,
139,2,91,48,93,52,34,138,16,45,97,125,19,3,49,19,3,67,18,12,31,12,31,12,
30,76,45,140,145,104,152,10,13,31,125,158,23,108,111,75,158,31,158,28,50,158,16,108,
111,85,112,124,255,45,1,172,33,211,1,255,48,15,2,226,97,219,1,20,17,255,177,15,
177,15,190,31,190,20,51,16,179,15,193,31,243,211,183,85,35,91,112,0,0,85,174,129,
177,17,45,176,21,250,41,7,129,49,81,48,24,0,162,0,23,2,178,1,255,86,110,227,
19,205,2,227,25,103,101,206,15,206,15,128,31,255,128,16,203,15,229,90,48,51,110,17,
112,135,103,129,212,202,60,38,107,17,49,131,15,131,15,131,14,85,110,62,105,70,129,13,
52,90,134,112,144,28,67,32,116,252,111,111,163,210,154,15,213,224,175,101,19,66,18,194,
190,101,68,144,226,57,201,161,24,4,201,226,110,135,160,43,86,22,36,5,116,36,12,116,
36,15,32,39,138,114,36,12,114,36,15,32,39,98,36,12,238,98,36,15,241,163,36,9,
102,36,15,160,81,181,33,247,13,5,121,52,14,5,47,65,10,21,0,64,4,214,47,3,
131,31,131,31,85,110,107,110,111,119,254,110,173,211,150,79,57,89,32,180,10,1,192,158,
124,15,15,124,15,124,15,116,2,235,20,101,120,99,101,80,101,100,115,32,129,0,97,207,
208,121,245,133,15,125,229,114,107,226,115,240,22,1,120,20,40,7,12,116,139,241,182,33,
95,119,105,100,116,206,104,125,48,252,178,249,107,42,41,64,2,180,116,252,33,110,204,15,
204,15,204,15,32,71,163,226,189,15,255,67,30,226,240,63,21,250,48,153,177,118,15,118,
15,67,31,7,67,31,67,31,133,8,109,101,109,99,112,38,121,136,1,195,16,107,44,208,
83,44,32,198,110,42,0,213,16,61,32,110,82,22,13,6,31,186,3,206,143,173,15,173,
15,110,46,116,101,114,248,109,105,110,111,64,155,245,164,15,210,24,51,20,151,246,65,42,
20,200,80,41,11,1,91,107,6,33,28,39,92,92,225,207,159,207,153,115,107,105,50,112,
156,209,117,101,205,158,190,210,101,112,28,116,104,253,16,5,175,97,96,110,117,109,136,98,
101,114,12,162,99,116,95,46,0,97,66,15,110,116,54,52,63,228,32,1,44,1,65,3,
42,105,115,95,102,114,97,128,99,116,105,111,110,97,108,20,8,224,111,118,101,114,102,120,
80,48,172,150,234,184,116,97,114,7,225,225,136,160,248,45,159,249,233,178,34,105,115,21,
130,40,190,159,215,33,170,31,255,111,31,98,12,204,243,86,15,86,2,1,133,88,15,88,
15,255,134,165,74,15,161,11,207,6,38,18,55,17,82,6,155,13,254,46,183,146,34,4,
241,18,13,31,107,15,13,31,180,15,223,180,15,72,15,180,15,119,66,163,12,101,176,82,
16,8,238,69,180,15,180,10,42,8,43,59,13,239,31,152,15,127,225,15,225,15,225,15,
225,15,225,15,225,9,210,42,41,127,226,44,108,1,12,0,162,3,231,42,245,41,214,27,
33,63,17,18,219,52,59,48,36,17,2,50,118,49,117,102,144,91,54,52,93,215,198,108,
101,204,81,234,40,13,3,41,245,148,45,67,64,43,48,187,84,255,34,1,83,80,117,68,
67,3,14,18,146,15,146,11,145,19,223,69,73,40,87,70,3,203,64,104,1,44,134,1,
175,64,111,159,4,12,0,132,71,225,64,110,165,163,198,52,101,2,110,160,113,78,85,76,
76,59,10,179,197,129,202,130,32,118,19,0,78,64,116,125,176,117,91,6,38,42,0,44,
9,161,191,132,73,3,61,128,32,69,82,65,78,71,69,252,114,255,75,0,121,80,48,3,
184,80,134,1,216,15,216,15,216,15,156,125,10,169,69,78,17,189,68,41,118,22,255,191,
70,95,70,95,70,94,219,100,12,2,170,80,51,216,240,191,141,47,237,95,6,87,139,226,
222,220,20,149,41,57,5,183,164,253,131,1,103,17,44,27,96,50,9,123,61,234,247,54,
1,159,255,40,2,125,208,102,40,2,48,28,45,52,255,14,1,224,5,131,199,130,15,114,
32,172,171,119,15,72,117,254,58,72,127,31,31,13,123,121,1,138,24,119,1,109,19,111,
145,144,121,15,121,15,241,4,44,241,11,126,96,116,252,105,110,238,3,27,31,27,31,27,
22,187,15,166,188,221,142,24,91,142,31,156,15,40,1,93,114,15,142,31,255,142,29,20,
31,20,31,20,31,20,31,20,31,20,31,161,15,15,20,31,20,31,20,28,57,32,110,99,
109,112,7,202,67,27,144,61,1,34,44,32,52,41,111,97,1,228,128,95,4,134,145,52,
98,14,64,15,32,150,34,95,2,65,0,53,65,15,32,53,65,15,193,65,15,34,110,117,
108,108,130,15,130,15,187,64,6,216,19,45,179,98,77,111,77,98,99,128,23,127,86,159,
86,150,63,55,5,7,160,16,73,31,73,27,116,64,121,112,101,100,101,102,81,81,117,4,
99,116,62,101,107,101,121,91,77,0,65,88,95,73,68,69,78,84,53,66,96,86,21,33,
32,27,32,96,132,112,114,96,101,115,101,110,116,102,241,202,66,114,30,111,105,64,238,74,
21,0,170,4,116,111,112,128,95,111,98,106,101,99,116,61,196,75,220,83,33,1,44,181,
153,119,97,218,160,100,10,95,122,0,115,123,2,70,73,69,76,184,68,83,93,135,8,39,
83,39,4,99,41,160,246,10,124,5,255,98,112,8,0,58,10,47,3,173,82,24,99,111,
117,47,1,68,163,104,97,115,82,95,34,96,111,114,108,1,44,108,101,114,252,114,95,167,
99,46,115,15,1,152,210,100,3,172,83,54,106,188,32,211,16,46,6,1,192,2,32,46,
31,92,18,209,17,11,0,51,0,31,1,48,125,32,252,125,59,37,99,119,2,211,98,237,
18,121,10,108,96,247,15,10,218,119,96,51,38,97,57,114,0,239,65,144,82,15,40,199,
180,6,173,3,205,197,114,111,111,116,8,32,109,117,89,16,98,101,32,97,220,110,32,126,
19,39,207,104,49,46,74,72,113,13,63,189,70,39,15,153,14,194,112,154,15,154,10,84,
114,8,97,105,108,101,209,98,121,116,101,240,115,32,97,102,201,192,54,243,159,15,159,5,
199,81,124,185,76,171,38,49,50,56,71,129,121,16,247,227,87,93,106,177,0,44,41,1,
82,214,127,17,218,130,255,176,15,176,6,144,229,163,2,48,0,160,15,122,117,16,31,135,
154,101,94,15,94,6,77,105,115,115,14,17,255,41,0,168,32,9,31,169,31,129,31,82,
44,10,161,241,0,235,145,65,236,2,34,25,2,34,141,69,111,46,87,19,31,21,50,86,
49,208,129,94,55,52,3,59,10,102,52,111,114,231,130,32,16,145,156,144,119,32,198,60,
132,56,15,0,43,43,41,72,146,121,4,125,200,57,119,132,48,234,34,14,85,102,4,2,
83,98,240,114,101,97,107,9,85,25,1,142,101,59,55,252,62,61,208,55,35,81,99,0,
186,144,190,18,26,3,239,26,66,105,31,105,16,104,20,34,32,64,84,17,78,80,231,98,
18,219,245,236,244,101,100,109,16,108,29,242,0,129,241,2,105,61,48,59,105,60,141,7,
100,59,105,235,0,105,102,233,5,117,71,105,12,93,46,112,17,150,1,61,61,48,41,6,
123,140,15,140,4,68,117,112,108,105,190,99,189,240,67,80,150,10,95,35,136,10,125,223,
71,244,42,112,89,65,38,112,7,147,7,225,177,109,5,176,112,114,45,62,229,41,15,4,
41,9,32,96,37,46,54,51,115,154,96,14,1,59,190,10,24,1,196,84,6,38,247,59,
45,161,123,39,2,17,4,48,46,107,105,139,178,86,65,76,112,95,83,84,82,100,63,100,
55,49,5,115,191,74,129,136,10,21,6,120,50,180,7,25,63,37,168,1,131,137,0,16,
0,91,48,93,32,63,11,4,192,32,58,32,34,66,97,47,20,115,3,47,50,16,35,69,
210,102,61,40,41,123,210,32,101,247,25,0,161,37,174,116,46,48,143,231,69,172,116,250,
15,160,95,66,79,79,76,24,7,98,203,1,203,203,38,21,5,105,21,4,49,59,198,41,
136,15,255,136,10,120,143,137,6,119,128,137,15,137,15,63,227,191,35,127,138,13,179,48,
138,15,138,6,242,23,133,143,211,235,46,229,27,242,10,242,196,32,105,137,209,91,0,62,
66,131,154,244,129,2,44,32,111,118,102,168,236,199,185,143,185,134,54,34,38,105,118,4,
0,69,1,255,6,0,62,0,155,95,155,95,155,86,83,3,53,95,88,67,7,84,1,77,
15,77,10,85,110,115,117,112,184,112,111,114,141,49,145,248,92,8,32,5,81,226,39,68,
48,48,115,39,69,53,109,15,109,0,13,187,1,32,109,15,109,9,79,117,116,45,0,111,
102,45,114,97,110,103,101,128,32,54,52,45,98,105,116,106,3,121,47,0,101,103,107,15,
107,15,107,0,20,47,95,200,73,78,84,252,31,105,118,253,31,253,20,63,250,191,250,176,
141,18,243,177,194,15,187,105,97,108,253,164,0,109,188,69,58,2,127,31,2,240,66,15,
115,31,0,100,32,110,111,110,45,115,99,124,97,108,206,112,79,2,149,161,5,18,36,87,
102,240,105,101,108,100,21,29,251,62,217,15,217,15,199,217,15,217,15,217,1,110,101,115,
157,86,224,15,255,224,4,1,143,79,55,13,213,184,115,12,223,98,154,39,6,199,20,118,
164,15,164,6,69,120,112,21,19,99,0,250,32,44,33,125,66,134,164,14,162,15,181,159,
106,15,33,181,159,100,97,116,97,180,153,100,111,56,99,117,109,63,96,21,31,182,158,47,
42,31,231,0,0,15,0,15,0,15,0,15,61,61,10,0,42,32,53,46,32,83,72,65,
0,82,69,68,32,82,69,83,79,0,85,82,67,69,32,69,78,71,0,73,78,69,32,40,
87,65,86,0,69,32,65,58,32,82,48,49,42,44,4,0,50,4,1,51,4,1,52,44,
0,32,83,50,56,32,70,73,88,16,69,68,33,41,68,0,83,121,110,32,99,104,114,111,
110,162,96,100,32,32,97,99,114,111,115,149,160,108,108,136,32,116,104,130,16,100,115,44,
214,1,8,114,105,101,8,0,72,84,84,80,80,44,32,77,67,4,0,115,52,0,32,176,
38,32,112,105,161,32,136,112,33,71,0,31,161,15,0,15,0,15,0,15,0,1,32,42,
47,7,147,223,136,240,145,1,95,109,117,116,101,50,120,121,80,109,117,180,148,207,145,109,
97,228,120,95,58,48,108,115,219,16,205,112,14,12,28,117,115,166,145,15,3,50,10,119,
105,114,207,155,81,203,84,17,15,28,129,114,118,60,0,22,2,50,32,194,16,65,112,186,
131,27,80,45,108,80,101,118,101,108,210,33,115,3,32,100,60,32,43,46,6,220,180,197,
0,109,10,114,116,39,44,224,108,9,16,0,95,109,147,0,100,111,180,117,98,210,176,100,
222,0,101,32,101,19,1,134,32,0,0,110,1,98,115,111,108,240,0,64,32,109,111,110,
111,116,165,16,99,143,37,6,94,1,33,0,205,16,58,32,83,72,98,96,108,121,32,115,
101,96,96,88,144,100,64,32,116,101,108,101,109,186,16,121,128,32,98,117,99,107,101,116,
142,2,1,124,5,104,116,116,112,95,114,101,156,113,95,168,2,148,7,23,4,115,112,24,
13,8,105,112,99,18,13,115,105,109,95,35,28,64,22,5,125,32,83,33,112,101,100,96,
66,117,100,103,101,231,0,8,244,118,122,111,159,96,98,19,2,231,96,81,112,37,9,32,
156,42,98,121,224,253,226,16,3,82,117,6,16,116,42,114,5,0,44,90,48,20,18,71,
0,114,3,37,17,116,113,109,101,109,115,101,116,138,40,52,0,48,84,150,42,98,41,202,
145,3,28,42,104,2,38,98,45,62,109,117,192,44,32,78,85,76,76,242,52,88,1,243,
29,193,7,1,45,62,150,17,153,3,91,1,45,0,255,72,42,53,96,38,7,79,40,85,
1,35,14,31,11,93,41,255,70,14,96,35,69,4,33,10,16,5,81,21,73,8,40,32,
255,72,14,77,34,71,4,72,35,73,10,91,37,247,1,73,11,124,41,32,15,0,107,40,
54,0,100,21,195,32,40,157,119,19,41,73,15,231,81,213,31,95,100,4,32,248,114,111,
121,216,29,56,178,149,26,40,5,152,19,15,146,16,78,6,82,37,81,4,114,101,109,97,
233,194,16,110,103,118,0,40,30,35,92,15,220,99,26,98,172,145,33,223,13,121,84,53,
48,48,94,48,92,54,84,0,232,0,249,12,45,116,112,119,215,101,1,32,37,36,0,60,
207,144,46,125,160,68,4,119,65,0,9,4,28,1,62,28,224,32,20,104,128,95,183,123,
208,152,176,9,5,58,33,226,201,1,41,43,0,143,223,8,5,66,46,22,126,4,101,120,
112,236,16,206,100,224,15,224,5,118,4,40,98,178,33,12,44,255,17,0,185,5,147,1,
214,11,90,18,26,64,252,80,232,81,192,58,32,71,108,111,98,7,144,161,33,35,163,68,
192,66,32,98,101,229,112,101,32,56,65,78,89,7,224,211,96,238,145,97,116,32,116,101,
109,112,116,202,1,99,108,190,46,253,87,247,86,221,192,246,80,71,240,47,222,15,255,187,
17,2,82,13,50,18,47,181,21,93,22,28,115,39,43,240,108,111,99,107,36,39,191,44,
119,51,16,19,207,214,87,3,20,32,6,124,47,117,110,86,11,29,141,191,78,10,30,161,
62,15,62,15,219,121,100,112,47,99,112,23,112,19,84,122,98,224,118,34,128,105,118,101,
15,23,98,129,26,112,120,7,32,99,117,114,114,129,140,225,119,111,114,107,101,114,177,82,
95,98,31,98,22,38,66,79,95,76,53,110,36,59,110,127,216,34,120,31,120,31,120,24,
121,25,171,66,119,33,32,182,62,107,21,18,2,45,13,1,40,122,41,111,3,254,62,24,
49,138,0,26,49,36,15,162,31,99,31,162,30,123,65,10,24,225,110,168,31,68,15,168,
28,67,3,32,0,117,112,32,116,111,32,96,119,16,97,110,116,96,176,116,102,114,111,126,
109,230,49,125,67,111,20,21,65,67,1,165,16,99,60,116,117,33,48,132,5,133,96,59,
225,101,120,120,104,97,117,36,177,18,57,209,78,178,19,117,248,112,116,111,177,31,44,5,
138,1,217,79,127,25,255,190,22,42,1,190,31,190,26,194,134,247,68,176,31,217,135,127,
252,74,11,177,84,31,91,8,26,87,197,177,103,4,116,148,97,107,202,97,40,153,1,32,
60,118,1,246,41,26,80,13,2,58,13,1,171,98,191,30,53,1,63,194,31,194,31,194,
17,42,2,130,111,94,18,102,117,252,110,100,16,63,16,63,16,63,204,4,76,31,130,9,
221,186,14,45,122,34,155,68,26,11,60,84,1,21,14,31,106,0,231,15,100,11,218,15,
218,2,99,111,114,251,49,0,134,81,99,219,15,221,161,223,147,231,15,231,15,219,231,15,
243,63,40,78,3,147,209,49,199,2,43,171,247,116,52,96,226,45,11,50,45,9,65,165,
46,15,46,5,222,51,46,2,87,166,40,15,40,5,52,40,2,109,170,127,249,63,78,31,
113,223,0,15,0,15,0,15,113,218,54,196,46,32,112,208,68,69,78,115,208,14,209,48,
47,49,46,49,7,208,27,112,32,83,0,84,68,73,79,32,84,82,65,0,78,83,80,79,
82,84,32,40,163,117,212,112,208,82,48,53,4,1,54,4,1,2,55,127,208,48,51,45,
83,48,53,255,124,209,100,15,0,15,0,15,0,15,52,213,64,36,82,132,0,111,117,114,
99,101,68,101,99,160,108,32,42,102,105,31,48,115,16,2,1,112,132,70,108,111,119,65,
83,84,176,32,42,97,115,59,32,19,3,99,94,32,224,32,42,110,97,109,157,82,27,128,
208,130,204,32,105,189,34,6,0,60,32,44,0,139,16,33,71,2,95,99,111,117,132,64,
32,105,24,43,43,41,178,18,221,144,99,109,112,130,40,34,8,115,91,105,93,46,78,1,
220,44,32,84,3,165,0,130,103,38,41,12,233,54,71,177,177,14,56,155,3,77,99,112,
202,8,109,252,99,112,199,15,199,15,199,15,199,9,68,0,196,15,255,196,8,31,0,193,
15,193,15,38,4,190,15,186,120,149,208,136,115,101,95,28,50,117,114,108,186,4,207,166,
3,15,0,183,0,10,2,104,111,195,1,216,193,137,139,209,115,122,23,5,112,111,114,23,
7,34,112,23,8,97,116,104,23,7,116,115,182,122,249,53,197,0,110,198,1,91,2,34,
118,1,0,115,58,47,47,34,44,32,56,65,193,5,123,32,102,112,114,20,16,102,33,43,
0,100,101,114,114,38,0,91,86,0,65,89,85,45,69,48,49,53,130,93,220,34,83,47,
84,76,83,102,160,25,234,208,117,112,130,1,203,128,105,110,32,52,112,108,30,112,45,32,
1,85,112,97,110,226,115,25,1,92,110,34,22,103,176,115,26,97,135,137,15,137,0,136,
3,55,41,32,33,74,25,7,229,116,171,18,29,19,117,110,115,105,103,102,110,115,0,235,
3,113,61,23,15,23,1,41,5,89,0,59,30,0,59,32,43,43,113,2,41,115,2,42,
113,60,61,51,50,1,251,65,42,113,62,61,49,50,55,193,10,3,61,61,39,35,39,112,
13,137,25,20,112,61,75,0,43,161,48,42,101,110,16,100,61,112,43,11,33,115,112,110,
0,40,112,44,34,47,63,34,41,129,23,0,99,111,108,111,110,61,134,224,131,221,144,22,
0,39,58,39,44,40,126,19,100,41,40,51,0,45,112,139,225,191,21,108,174,61,27,6,
186,0,56,0,63,5,2,58,40,0,70,41,41,0,109,83,33,104,108,157,1,104,120,108,
62,61,240,16,14,31,14,16,79,4,105,0,61,48,59,105,60,104,108,59,1,171,38,33,
105,115,97,108,110,117,72,109,40,40,19,26,41,112,141,32,41,131,170,145,8,1,33,61,
39,46,39,12,8,70,45,2,30,206,1,112,121,40,124,34,112,32,44,104,108,41,59,10,
1,91,104,128,108,93,61,39,92,48,39,167,3,63,186,2,94,33,109,37,221,8,249,1,
31,2,45,49,91,5,32,139,6,110,176,0,227,3,112,227,2,112,247,227,0,188,32,10,
4,53,235,15,250,22,241,21,84,2,32,43,49,59,113,60,98,0,59,113,197,247,1,123,
249,5,100,105,103,228,240,249,12,24,42,113,41,86,12,133,0,110,42,49,40,48,85,43,
41,6,41,31,32,45,39,76,48,39,170,0,162,35,33,110,38,114,62,240,54,53,53,51,
149,14,28,20,129,50,142,4,76,44,112,34,16,16,1,91,112,34,22,125,246,32,185,102,
226,0,60,220,96,133,11,29,2,75,9,192,34,56,48,34,44,51,167,147,163,0,28,115,
110,141,52,210,50,202,49,44,34,37,32,115,37,115,34,44,139,34,61,39,128,47,39,63,
34,34,58,34,58,48,195,62,33,107,70,110,62,61,48,220,17,139,21,12,110,60,59,1,
252,100,70,48,50,58,36,32,108,95,192,108,101,99,192,113,117,16,101,114,121,32,147,128,
105,97,108,12,105,122,126,194,178,49,106,101,99,116,80,32,109,97,108,126,16,109,70,16,
97,48,114,103,117,109,131,192,237,160,110,100,64,32,111,118,101,114,102,96,80,46,67,138,
205,76,2,95,97,112,112,141,0,40,33,174,19,111,117,116,44,28,36,99,97,54,112,10,
5,187,64,115,56,16,213,23,118,97,16,108,117,101,44,68,2,101,110,99,28,111,100,162,
82,233,90,39,2,104,101,120,0,91,93,61,34,48,49,50,51,0,52,53,54,55,56,57,
65,66,224,67,68,69,70,34,34,79,34,79,34,78,109,115,2,59,35,64,66,35,10,146,
83,199,65,61,246,33,132,3,1,33,40,78,53,69,32,83,17,70,64,76,49,50,48,80,
60,69,45,39,10,6,95,55,10,7,92,48,10,5,126,8,32,246,4,110,61,1,94,2,
63,49,58,51,59,105,102,214,40,166,16,19,16,45,12,17,41,95,43,28,0,37,41,2,
41,62,16,91,40,32,2,43,43,46,93,200,0,206,35,17,148,123,29,11,39,37,28,39,
59,17,11,46,17,236,64,62,52,93,203,24,15,24,0,38,211,80,59,125,21,32,28,1,
15,27,1,183,36,29,220,108,235,105,108,100,95,31,231,19,8,80,15,208,156,58,208,96,
97,109,115,47,136,101,251,17,135,101,11,0,95,137,101,40,33,119,13,4,244,11,133,1,
48,130,4,36,1,76,3,124,124,124,33,86,4,46,5,151,3,162,91,33,3,59,25,134,
69,111,115,101,64,176,2,102,105,114,8,115,116,61,50,3,119,104,105,108,14,101,4,16,
133,1,11,3,105,115,115,112,110,97,252,128,48,77,177,80,112,238,241,100,9,107,24,115,
61,112,151,2,16,33,112,104,97,65,52,15,41,38,38,42,112,76,80,95,158,39,217,12,
108,5,151,95,55,3,124,124,194,0,23,55,2,117,2,197,4,107,76,88,112,45,107,8,
115,41,59,136,2,107,101,121,91,129,60,240,95,83,84,82,93,44,195,34,91,14,6,56,
34,107,80,80,54,1,111,10,0,101,28,121,41,138,12,109,68,25,0,44,107,115,236,44,
107,179,64,79,1,107,178,70,23,31,23,31,251,102,2,233,2,61,233,13,29,1,66,15,
66,15,66,4,5,244,0,34,121,96,123,10,74,115,111,4,110,80,13,145,114,32,106,112,
61,132,123,46,209,16,44,46,111,107,184,18,98,125,117,18,106,112,95,46,147,118,36,38,
188,106,112,253,3,83,66,236,0,12,2,41,239,13,192,112,61,106,112,46,112,147,15,147,
15,235,147,0,175,84,123,247,26,118,247,17,58,37,225,20,106,44,169,27,110,168,25,118,
168,16,46,3,110,140,38,38,113,15,113,2,118,115,91,22,112,64,93,41,41,110,45,45,
10,18,33,152,110,124,124,14,64,202,10,124,124,82,132,200,118,115,44,38,16,44,110,203,
31,203,18,163,5,19,36,0,110,41,59,15,35,110,128,102,227,91,2,3,50,38,38,33,
158,90,156,49,134,51,132,44,38,141,81,34,38,34,44,87,2,255,101,13,65,1,57,15,
57,8,75,33,167,17,176,0,40,15,253,98,10,61,98,5,41,15,41,11,210,3,84,2,
141,12,87,207,51,154,8,188,16,98,239,208,107,81,36,43,126,43,158,19,128,63,254,31,
146,47,78,2,58,11,125,39,84,117,14,92,161,113,99,105,141,33,110,99,216,97,115,101,
205,161,53,41,97,117,203,148,240,255,43,37,124,198,193,149,127,199,122,112,198,146,36,80,
93,1,138,97,25,0,116,93,128,119,101,114,179,13,182,97,204,145,98,0,98,34,15,34,
5,98,34,1,253,166,148,97,86,177,44,0,147,96,85,1,98,185,15,0,158,45,26,0,
232,8,159,144,244,91,100,101,12,113,0,95,99,104,117,110,107,101,100,32,95,98,111,100,
121,235,10,114,97,134,119,222,6,11,0,95,108,101,110,2,111,247,2,105,166,87,251,1,
44,25,2,12,4,171,20,48,144,29,15,0,60,78,5,52,1,113,9,99,114,108,46,102,
45,0,124,16,2,0,40,36,0,32,43,243,77,1,75,192,92,114,117,194,194,147,38,1,
186,157,225,123,4,108,105,110,101,89,1,69,0,187,54,249,85,2,45,32,79,7,183,177,
72,1,44,7,161,0,195,68,17,16,6,62,32,49,54,60,206,169,132,0,98,117,102,91,
50,48,93,59,251,225,149,18,3,44,211,1,174,5,71,5,117,160,48,4,29,17,5,93,
152,0,195,51,241,3,115,101,109,207,40,33,124,193,17,64,74,5,39,59,176,161,81,210,
205,31,0,41,38,6,161,183,33,42,43,3,87,191,93,87,188,104,54,0,42,3,55,208,
104,55,209,104,173,79,198,120,86,191,55,49,104,86,189,10,50,224,252,110,111,207,35,85,
3,220,48,14,0,251,227,61,6,61,47,176,103,31,0,77,32,15,32,212,3,116,111,212,
117,108,213,6,38,53,0,44,88,17,194,3,1,84,4,61,32,69,82,65,78,71,254,69,
127,17,86,2,175,5,105,146,17,1,227,32,248,1,175,148,13,89,35,229,29,133,16,41,
134,16,50,33,52,103,141,6,7,243,31,19,59,59,58,245,67,1,62,23,141,37,112,1,
10,5,45,197,34,60,32,50,55,117,13,53,1,36,0,91,86,145,85,1,39,92,166,114,
112,210,19,4,43,49,21,4,110,255,98,255,45,4,82,8,204,0,83,14,33,145,43,52,
31,38,34,5,223,158,69,211,25,20,16,79,33,41,58,43,39,63,237,160,239,39,3,89,
19,10,2,236,2,43,126,54,30,255,138,54,127,254,193,97,0,171,100,97,6,5,241,116,
23,86,4,45,191,31,5,167,112,163,53,63,2,152,65,72,3,61,120,2,247,34,1,177,
47,177,43,99,117,0,43,4,110,32,131,16,187,65,2,185,33,99,241,243,9,255,184,36,
99,201,178,2,33,76,52,34,33,35,36,37,38,0,39,42,43,45,46,94,95,96,56,124,
126,34,210,241,218,46,190,85,97,109,94,101,54,77,228,226,217,7,216,3,40,41,4,61,
56,61,49,52,109,1,43,108,39,21,34,67,8,111,110,116,89,208,45,76,101,110,0,103,
116,104,34,44,49,52,41,68,61,61,130,32,124,124,10,66,8,55,3,66,15,66,7,84,
114,97,110,115,102,112,101,114,45,69,181,193,28,144,69,0,55,207,69,2,67,31,67,29,
77,246,32,99,78,241,164,17,71,65,19,251,50,56,30,60,51,50,4,210,99,121,101,112,
92,116,106,63,120,176,243,30,105,49,43,207,103,48,105,193,75,63,75,63,32,50,14,34,
145,53,59,42,7,31,3,45,23,63,85,1,67,101,62,61,247,104,100,68,11,21,6,45,
109,101,211,255,165,82,29,0,191,22,64,35,4,172,90,76,5,224,16,108,5,43,85,112,
255,21,4,103,67,16,10,2,74,156,66,2,64,239,3,19,1,255,87,0,4,64,23,2,
4,65,180,79,76,0,54,18,144,141,1,196,240,82,48,50,47,82,48,51,5,3,0,52,
3,0,53,32,70,73,88,8,58,32,78,134,32,98,108,111,99,22,107,2,32,180,112,97,
201,51,112,111,108,34,108,106,0,115,121,110,236,32,111,110,129,156,16,100,32,112,114,101,
118,116,32,0,105,118,101,32,98,121,116,101,15,154,241,34,1,89,176,246,240,72,84,84,
80,44,32,102,79,208,70,0,33,226,241,35,100,132,101,102,73,1,68,78,83,95,106,193,
0,73,78,70,76,73,71,72,84,68,32,56,38,133,112,116,104,131,144,100,64,95,109,117,
116,101,120,37,48,103,144,95,100,110,115,33,16,111,108,18,0,1,43,48,80,84,72,82,
69,65,68,32,95,77,85,84,69,63,1,73,84,128,73,65,76,73,90,69,82,87,48,3,
78,151,53,3,105,110,102,108,105,103,132,104,116,13,131,116,121,112,101,126,0,29,155,1,
117,155,0,6,128,93,114,111,115,116,142,91,134,240,241,192,15,2,112,111,114,15,0,70,
54,14,0,39,4,97,100,100,37,192,102,50,111,156,128,101,115,137,16,93,1,97,105,144,
95,114,99,59,230,243,100,111,231,32,161,10,3,97,98,97,110,14,1,100,116,16,89,198,
12,109,117,19,7,53,48,100,18,0,99,66,118,38,193,68,110,115,65,80,17,83,7,188,
0,27,65,195,3,118,111,105,100,32,237,248,6,114,186,48,169,48,40,21,1,226,81,92,
11,185,166,17,40,38,39,26,56,68,5,28,62,143,97,231,19,11,51,193,77,11,117,110,
79,15,79,1,199,150,141,154,2,42,28,1,15,16,111,108,118,160,48,231,63,2,157,2,
173,160,114,103,162,1,214,10,76,128,181,131,17,40,20,12,41,43,0,102,31,104,97,16,
131,103,16,67,48,115,101,116,40,38,14,2,190,44,218,145,209,196,16,2,26,81,8,2,
46,138,16,18,102,95,32,108,121,96,0,65,70,95,64,85,78,83,80,69,67,28,8,115,
135,205,0,249,17,30,0,83,79,67,75,220,225,200,69,65,77,118,15,42,114,93,134,226,
17,34,114,18,97,103,101,116,31,5,40,115,248,116,45,62,43,33,135,0,9,0,37,33,
93,128,153,156,4,38,114,142,0,148,31,40,38,42,1,63,141,22,12,1,33,38,198,31,
120,21,51,10,114,41,61,62,48,101,36,0,133,4,104,9,70,34,100,101,201,200,0,111,
121,54,3,99,118,135,14,31,10,255,86,2,79,1,139,0,9,0,95,46,19,0,32,68,
8,19,57,243,17,45,62,230,16,30,113,50,17,45,62,255,250,35,15,1,255,32,16,1,
205,1,57,193,51,130,154,10,249,238,81,97,108,153,15,239,15,152,3,142,15,142,15,7,
225,55,124,37,147,17,95,119,105,116,104,127,234,0,166,67,139,171,178,18,17,9,186,18,
119,132,83,193,17,0,101,100,66,117,100,233,16,89,208,93,7,2,44,26,47,123,193,237,
33,44,230,51,42,193,105,5,95,101,120,99,101,83,64,205,18,71,36,5,70,38,70,4,
105,110,95,73,1,32,136,97,52,59,122,69,105,110,54,19,4,14,54,230,19,75,0,5,
96,116,111,110,40,193,194,32,73,78,69,84,44,151,66,89,32,104,97,52,41,200,129,49,
236,81,37,14,54,255,38,7,58,192,38,1,18,210,80,63,80,63,80,63,80,63,31,80,
57,69,3,80,63,80,54,32,7,102,108,97,2,103,5,17,65,73,95,78,85,77,0,69,
82,73,67,72,79,83,84,125,203,22,40,85,57,190,3,77,59,71,20,208,2,48,11,34,
130,17,6,63,16,0,58,32,45,49,147,11,33,44,0,54,52,38,225,101,109,108,0,67,
187,19,37,0,109,97,105,110,109,96,95,184,109,115,40,19,3,73,53,38,0,60,145,179,
63,143,130,195,31,215,31,112,193,216,34,81,117,45,51,120,59,32,125,233,63,46,95,126,
95,126,80,61,127,246,110,5,79,126,95,79,3,128,5,250,2,88,11,43,62,43,90,63,
68,15,68,1,148,95,148,95,41,99,228,97,108,61,0,40,49,31,38,32,10,108,182,63,
65,64,73,16,179,63,43,23,8,160,177,48,110,112,185,233,16,116,102,63,89,86,3,16,
5,41,66,192,252,37,115,41,176,12,2,54,48,49,9,25,35,49,8,127,16,1,49,6,
12,2,252,13,254,16,229,32,85,67,44,195,138,50,51,92,97,116,116,114,126,113,7,1,
79,25,15,63,4,29,2,56,15,114,95,67,48,99,67,93,19,34,2,44,32,67,76,5,
49,77,0,79,78,79,84,79,78,73,67,243,160,93,142,7,99,118,227,32,87,15,87,4,
168,86,255,33,13,174,4,124,16,174,9,170,8,25,2,48,13,166,0,82,100,103,48,99,
104,50,81,101,36,4,44,5,61,150,67,5,0,84,69,95,68,69,192,84,65,67,72,69,
68,61,8,105,0,222,104,226,19,162,6,5,0,66,2,104,191,0,71,4,251,254,127,23,
113,41,130,161,243,226,139,10,218,6,169,13,255,193,111,39,111,193,111,193,111,50,111,41,
53,135,15,135,9,1,41,84,116,105,109,101,115,112,101,108,99,32,38,81,220,18,95,55,
64,21,1,40,59,220,28,0,17,115,1,49,123,68,199,64,95,110,131,235,65,94,66,37,
32,49,48,48,254,0,158,42,7,2,0,0,5,97,19,80,116,118,142,16,186,99,131,177,
40,84,1,208,193,46,1,47,46,3,205,34,5,110,35,5,68,208,103,41,89,3,136,19,
255,31,8,67,64,91,4,94,1,129,49,95,10,114,48,44,8,14,45,44,10,185,79,127,
124,119,104,105,108,222,101,217,50,213,115,199,17,105,113,119,25,145,187,171,241,197,0,100,
119,97,216,42,112,53,32,20,182,0,1,55,1,61,32,69,84,73,77,69,168,68,79,85,
235,64,98,65,0,107,186,82,255,64,67,102,7,26,154,77,142,47,143,98,86,197,95,197,
95,255,80,7,197,87,63,99,229,147,87,66,215,133,114,100,247,132,255,113,105,223,120,29,
4,161,15,161,12,231,47,231,47,231,47,95,231,47,184,5,115,145,4,150,138,130,102,152,
81,95,2,112,197,128,110,116,95,100,105,114,97,251,138,112,97,116,104,93,17,19,9,115,
84,108,61,102,0,114,191,208,40,30,1,44,96,39,47,39,41,59,26,2,61,0,91,40,
53,49,50,248,192,105,106,80,108,41,18,123,124,243,32,110,134,247,115,108,45,197,83,2,
59,33,0,110,62,61,150,84,56,0,4,41,41,69,253,40,33,110,41,123,81,82,1,48,
93,61,99,0,59,10,1,49,129,10,0,92,48,39,59,125,101,36,0,150,123,36,244,24,
0,44,137,2,110,41,36,2,210,110,36,5,125,10,38,1,32,14,102,40,1,33,113,8,
44,34,46,34,137,51,32,102,64,100,61,111,112,101,110,33,2,79,0,95,82,68,79,78,
76,89,124,0,79,95,68,73,82,69,67,84,8,79,82,89,175,2,102,100,60,48,99,165,
12,65,18,111,107,61,68,18,32,0,41,120,61,61,48,42,1,2,64,74,64,15,0,33,
184,61,48,41,31,1,46,2,59,4,111,193,34,193,136,168,113,117,101,117,101,75,50,129,
175,255,133,21,129,165,111,175,111,160,201,19,182,47,127,50,227,47,127,227,47,227,36,123,
21,17,18,15,0,19,18,125,3,79,9,240,83,32,124,9,0,82,68,87,82,177,254,144,
54,52,52,67,52,44,0,60,181,81,1,56,88,102,111,114,32,40,59,59,231,129,5,92,
148,116,8,112,105,199,0,96,149,99,34,253,51,21,59,93,159,179,15,93,159,151,56,146,
1,72,50,102,102,84,96,127,82,69,88,185,0,9,2,78,246,66,22,163,153,5,33,154,
15,154,12,242,21,147,240,31,163,15,163,15,163,15,163,15,163,3,101,114,114,4,110,111,
225,66,73,78,84,82,41,113,225,17,116,105,110,102,65,29,7,14,112,69,192,87,79,85,
76,68,66,189,1,174,81,63,131,8,39,154,102,23,126,65,9,3,31,144,97,115,128,95,
109,97,120,95,114,116,22,8,255,236,15,135,31,95,0,59,47,227,15,31,95,227,7,28,
125,52,115,108,39,0,123,54,192,220,101,125,59,0,10,110,97,110,111,115,108,101,212,101,
112,181,64,108,108,150,125,32,57,105,1,255,39,60,164,79,105,100,200,53,180,34,179,36,
200,48,177,34,15,176,35,200,60,171,33,199,83,59,100,111,123,24,114,99,61,56,38,55,
36,41,59,125,97,214,98,40,114,99,60,216,82,151,18,61,206,61,179,19,168,66,25,1,
41,123,55,23,90,7,54,125,59,40,242,58,110,9,0,248,129,99,112,96,95,104,116,116,
112,21,96,220,0,115,130,116,215,10,109,101,116,104,111,192,32,57,19,9,117,114,36,16,
16,9,54,0,114,121,25,190,81,97,109,92,224,25,9,102,105,101,192,108,100,115,95,99,
115,91,112,23,9,48,105,102,95,110,36,112,21,32,116,99,10,104,50,11,112,9,241,98,
111,100,121,1,49,12,100,101,109,112,95,107,101,19,22,0,104,66,105,115,64,32,108,116,
97,124,44,10,141,79,253,225,224,1,235,98,240,1,117,239,143,208,70,3,17,1,80,160,
103,141,179,23,96,12,1,248,95,115,122,131,0,31,6,124,3,31,4,12,1,255,31,2,
222,67,187,36,115,37,245,79,245,76,47,12,183,32,255,17,12,241,72,232,47,232,47,50,
15,77,63,77,61,38,79,31,89,15,38,79,40,231,25,18,214,193,91,49,50,196,56,93,
175,195,91,49,54,9,1,225,32,230,91,9,225,61,240,43,49,115,114,204,64,8,32,236,
115,101,82,35,42,32,40,46,34,51,218,47,212,255,21,218,17,212,232,83,19,5,84,49,
252,71,38,49,139,2,100,113,115,116,5,42,51,118,0,208,50,125,192,44,32,102,117,108,
108,133,32,146,7,48,42,52,43,52,29,4,154,4,98,117,112,105,108,100,95,175,35,25,
64,97,240,40,103,188,42,90,0,125,6,113,115,123,12,82,33,112,240,108,101,110,61,204,
118,113,6,210,117,16,6,105,216,112,37,115,1,1,34,22,131,178,0,48,12,93,63,6,
144,179,136,63,39,41,63,0,34,38,34,58,34,63,34,41,120,58,34,34,35,0,202,51,
99,1,230,48,124,254,124,211,144,178,131,17,1,168,134,99,7,63,73,24,18,129,193,48,
91,50,48,52,56,93,26,96,55,79,65,54,0,254,0,48,252,3,123,1,109,112,2,40,
209,53,34,80,79,83,84,34,255,135,103,239,37,51,3,133,54,58,160,56,0,20,0,161,
16,61,18,4,41,74,160,83,0,113,2,220,16,95,104,224,101,120,91,54,53,14,32,43,
50,13,6,164,105,107,11,10,105,110,51,32,48,35,32,243,74,74,40,32,105,107,111,0,
222,54,168,20,24,4,15,3,16,10,4,62,16,165,2,104,97,50,53,170,54,88,1,40,
167,68,117,233,0,56,184,0,252,42,41,104,34,172,4,11,0,77,32,157,4,35,209,31,
55,15,55,6,217,7,236,0,11,7,58,32,34,158,34,67,0,16,17,218,7,171,148,105,
107,70,97,31,7,38,222,2,56,38,13,2,221,241,86,65,89,4,85,45,102,17,45,118,
50,58,37,254,115,2,0,237,240,147,4,82,11,242,0,82,1,192,128,255,246,25,18,1,
42,208,86,10,145,42,213,15,213,7,147,4,255,75,8,146,21,112,0,119,23,17,2,24,
97,44,36,211,6,71,75,32,209,6,11,0,41,44,10,49,34,32,0,37,115,32,72,84,
84,80,47,0,49,46,49,92,114,92,110,72,29,47,16,58,20,0,220,0,14,1,85,115,
101,144,114,45,65,103,199,176,58,32,254,1,2,47,22,3,34,10,34,88,45,86,32,97,
121,117,45,73,232,17,111,116,0,101,110,99,121,45,75,101,121,49,58,0,46,51,50,35,
2,29,16,10,34,6,67,126,128,60,0,45,84,121,112,101,0,58,32,97,112,112,108,105,
99,1,166,96,111,110,47,106,115,111,110,3,38,1,33,5,76,101,110,103,116,104,137,63,
0,122,117,22,4,110,101,99,41,1,206,58,157,131,20,1,86,4,44,10,168,55,137,68,
3,123,67,161,1,95,86,69,82,83,73,252,79,78,153,16,20,18,58,96,90,100,13,32,
181,5,250,68,15,1,58,28,82,206,2,28,34,27,37,62,47,107,62,38,88,16,32,255,
178,123,95,31,95,31,71,254,69,94,31,94,31,94,31,94,17,109,67,1,3,11,31,207,
11,20,9,31,9,31,9,16,10,40,183,119,109,129,247,13,7,133,50,22,23,70,24,2,
233,0,15,19,55,15,63,55,12,30,8,48,15,48,15,104,0,109,24,10,40,15,53,138,
47,1,16,10,50,5,73,102,45,78,249,20,0,45,77,20,1,155,8,61,15,61,15,19,
11,255,57,15,57,15,119,7,170,7,60,162,211,49,243,18,212,60,15,19,2,213,55,250,
17,211,58,47,42,32,82,0,48,50,47,82,48,51,32,80,0,82,69,86,69,78,84,73,
86,0,69,32,67,72,69,67,75,58,8,32,82,101,0,32,118,101,32,101,12,120,97,212,
160,176,148,32,98,121,116,129,208,240,66,69,70,79,82,69,47,210,9,215,96,32,115,66,
160,101,116,33,32,220,42,47,98,202,240,240,65,1,95,51,2,36,132,243,37,64,146,32,
54,52,157,4,129,178,188,143,188,143,69,114,191,50,114,184,97,100,100,233,32,102,120,111,
32,42,115,0,41,0,86,177,61,83,100,204,114,99,15,0,21,0,111,108,137,0,134,33,
224,95,119,105,116,104,120,231,153,41,162,5,242,38,47,0,44,32,198,143,56,148,82,0,
166,192,29,105,18,33,41,0,194,1,241,6,102,117,110,62,100,240,15,240,8,192,6,71,
2,17,112,45,51,249,210,17,45,51,206,16,147,17,205,16,142,229,14,1,227,243,146,111,
80,110,95,100,6,97,140,148,109,226,201,251,14,97,105,234,3,59,32,9,0,161,0,11,
5,18,11,1,61,4,0,45,62,97,105,224,95,110,101,120,116,58,196,145,1,44,0,70,
109,28,0,188,6,109,97,105,207,17,95,238,109,188,5,241,4,38,1,60,187,115,139,8,
190,147,96,98,114,101,97,107,143,210,182,0,99,44,97,110,184,1,15,35,40,116,4,102,
97,184,109,105,108,229,160,14,4,28,1,116,114,80,1,16,6,112,114,111,116,111,99,111,
126,108,108,4,67,2,94,242,31,232,18,17,255,2,99,8,110,116,108,34,2,44,32,70,
95,249,196,64,70,76,153,240,150,245,194,98,56,0,37,11,142,83,37,3,29,0,204,241,
78,79,78,90,227,249,85,3,99,114,85,0,211,1,196,64,49,4,150,4,255,87,17,12,
10,189,19,162,2,52,0,14,20,168,18,55,1,3,9,25,235,236,80,82,79,71,82,69,
12,83,83,84,130,180,19,112,111,108,108,69,58,0,112,62,2,123,32,46,70,6,44,48,
32,46,101,118,115,80,197,33,80,79,160,76,76,79,85,84,18,0,114,19,6,60,48,32,
95,161,29,161,184,1,70,1,40,38,151,69,0,99,224,104,35,41,172,18,62,32,173,208,
174,95,154,160,89,32,9,5,58,237,17,41,193,4,127,61,1,208,21,199,210,123,1,97,
240,221,31,221,24,115,252,111,95,214,0,229,146,226,18,16,16,67,32,205,224,239,108,98,
99,67,35,3,101,7,62,177,0,197,64,75,32,9,49,1,111,112,100,21,83,79,76,95,
10,83,134,16,69,222,0,83,79,95,69,240,82,82,79,82,120,48,62,3,8,1,109,17,
255,163,2,62,1,121,5,63,164,116,30,64,242,200,9,14,0,248,102,114,101,192,48,27,
51,20,16,240,163,36,32,255,92,36,179,63,179,63,179,55,245,18,27,19,229,207,229,207,
23,229,207,229,202,130,88,125,132,81,65,99,99,36,111,117,96,16,101,97,243,80,115,117,
32,99,99,101,115,115,60,112,32,115,6,101,42,17,160,3,32,111,110,108,121,248,32,117,
110,19,0,183,49,89,81,172,130,23,0,129,21,64,105,108,117,114,101,46,128,81,195,91,
180,38,1,95,116,111,116,173,19,189,18,125,76,0,95,13,82,80,176,226,242,66,64,37,
5,60,255,51,106,34,79,34,79,34,79,34,70,105,7,238,1,66,38,255,250,47,250,39,
193,33,248,47,248,47,248,47,248,47,248,47,127,248,47,166,15,189,58,37,0,36,35,233,
18,203,57,84,246,82,151,72,66,9,49,233,9,132,20,23,50,34,0,227,116,32,198,17,
113,32,43,151,22,45,183,164,114,254,45,24,8,206,69,206,115,253,32,128,12,119,97,17,
7,32,65,71,65,73,78,18,11,87,79,248,85,76,68,228,67,68,90,83,3,253,15,186,
10,105,17,37,43,61,161,6,110,134,96,255,21,99,16,111,114,100,95,215,208,114,105,99,
255,44,54,129,20,47,50,44,49,67,19,96,4,105,63,105,63,189,57,2,40,16,31,137,
2,185,17,218,51,102,129,117,255,187,6,186,17,33,17,139,63,139,63,65,142,69,4,131,
52,65,8,159,32,82,69,67,69,7,1,76,64,79,79,80,58,32,78,23,0,82,1,197,
16,99,118,40,41,32,109,111,132,114,101,11,148,116,104,97,110,97,33,79,24,51,41,52,
11,146,39,244,115,112,141,224,51,220,56,52,41,240,23,36,213,0,97,99,81,136,55,49,
17,3,43,32,49,243,16,173,150,115,112,255,30,147,137,55,118,48,140,63,140,63,41,4,
178,118,61,22,127,184,79,44,31,184,79,184,71,194,63,194,63,194,55,73,255,232,192,193,
63,193,63,193,57,183,1,196,63,196,52,28,0,255,199,63,222,15,222,15,222,15,222,15,
250,62,87,8,176,87,3,10,115,143,18,98,117,102,95,115,112,120,97,99,101,76,0,197,
39,189,25,197,32,49,15,3,0,220,18,111,131,56,2,97,108,108,111,134,119,131,2,40,
188,117,112,116,111,24,54,31,94,6,241,4,53,6,4,116,179,32,67,104,101,172,99,107,
244,1,62,2,114,177,3,100,6,0,4,101,97,44,97,40,69,79,70,41,2,32,42,160,
115,116,105,108,108,32,24,104,97,115,204,176,91,97,32,100,97,1,114,224,118,105,97,32,
77,83,71,224,95,80,69,69,75,167,0,205,33,181,38,96,112,101,101,107,95,43,100,205,
69,112,247,196,241,255,34,180,17,38,34,3,189,18,69,5,155,21,111,40,0,164,2,85,
68,169,0,69,68,194,143,0,32,112,114,105,103,104,2,16,62,17,231,1,32,2,98,249,
96,100,97,114,121,32,226,224,128,148,32,79,75,56,51,238,59,27,207,255,27,207,27,207,
133,90,182,6,151,17,103,48,146,18,131,87,255,91,20,123,92,186,79,186,75,53,4,50,
4,146,95,146,95,255,146,81,145,88,97,47,1,196,129,2,232,21,130,15,130,15,255,161,
80,8,149,60,1,142,87,199,0,35,5,109,39,72,15,125,147,38,45,202,91,151,68,11,
111,11,111,71,3,50,23,11,110,0,82,71,2,93,136,16,39,92,48,126,39,207,94,15,
84,83,212,13,6,74,62,28,0,109,160,101,109,99,104,114,19,2,44,76,2,6,44,94,
52,216,239,53,32,70,73,88,8,58,32,83,159,1,116,32,72,84,20,84,80,253,18,111,
66,144,32,102,114,195,148,192,173,80,118,97,108,105,12,48,71,144,193,177,87,42,104,100,
114,95,27,96,188,113,124,116,114,2,0,109,4,117,242,121,242,182,4,33,7,40,4,122,
9,236,33,73,110,99,111,109,40,112,108,101,79,48,104,120,64,101,114,230,115,26,243,110,
193,111,100,46,65,85,48,166,18,161,92,0,110,99,109,112,96,3,34,162,1,0,47,49,
46,48,32,34,44,57,24,41,33,61,249,163,33,15,49,46,49,5,33,5,41,18,16,10,
33,105,115,100,64,105,103,105,116,40,40,29,160,105,44,103,110,1,65,199,0,41,120,18,
57,93,205,35,1,32,35,15,35,8,49,48,36,15,36,15,6,49,36,3,12,3,50,93,
33,61,39,228,32,39,126,1,115,115,114,176,165,19,35,16,1,161,2,37,42,115,32,37,
100,34,59,36,64,239,1,41,139,225,188,18,253,2,60,32,12,49,48,231,18,13,2,62,
32,53,57,6,57,187,26,24,17,111,117,116,95,115,208,116,97,116,117,92,240,42,12,7,
170,210,134,100,202,132,22,1,101,116,97,103,37,17,113,7,1,95,115,122,109,193,240,64,
24,4,91,78,48,112,39,70,242,0,80,95,99,69,246,44,132,32,105,14,0,104,117,110,
107,64,66,25,89,244,108,111,21,32,4,2,100,101,99,224,108,97,114,101,100,50,3,153,
1,29,36,127,72,97,27,47,23,36,207,116,36,3,153,0,8,3,60,242,32,42,38,123,
10,18,3,83,48,165,64,200,1,223,15,3,185,224,35,6,203,52,111,3,101,185,0,109,
6,191,43,2,110,8,134,34,33,1,109,65,6,0,62,68,14,173,4,84,108,165,211,198,
53,40,44,1,45,157,3,15,95,145,20,48,156,32,111,2,115,101,112,61,195,101,52,109,
3,39,58,39,44,62,1,110,2,220,40,33,31,0,109,1,38,1,61,63,3,188,24,88,
102,111,114,39,209,76,6,99,34,3,59,4,99,60,47,0,59,99,43,43,41,1,66,1,
105,115,97,108,110,117,109,129,103,45,42,99,41,38,38,33,230,0,1,123,1,34,33,35,
36,37,38,39,0,42,43,45,46,94,95,96,124,120,126,34,44,30,0,106,15,106,9,98,
0,43,30,49,106,0,219,0,106,5,98,15,60,51,50,9,151,17,42,99,192,32,92,116,
39,41,4,124,124,34,14,61,61,49,50,55,79,106,9,101,17,64,18,164,16,49,53,62,
1,99,198,105,146,32,153,48,97,115,101,157,49,150,21,6,67,218,80,237,128,45,76,101,
110,103,200,116,104,58,1,48,49,53,197,227,248,17,137,167,2,99,108,216,112,91,51,50,
155,33,204,123,48,17,144,195,9,118,112,21,0,31,36,247,58,0,78,38,23,0,60,223,
18,13,193,37,2,216,32,15,126,50,51,3,230,33,203,0,41,32,118,112,52,43,43,243,
22,118,56,33,241,28,118,112,239,164,39,31,0,158,244,96,0,91,13,0,99,80,150,0,
199,90,6,20,12,97,4,108,45,45,17,19,94,1,63,178,84,73,1,175,86,225,2,143,
91,79,33,112,121,189,25,3,44,87,0,3,0,16,144,11,20,118,24,104,51,212,16,177,
5,32,105,187,228,250,0,118,108,63,7,0,209,16,224,146,166,79,184,19,77,3,105,93,
31,122,11,131,116,73,1,79,52,217,82,78,85,76,106,76,237,57,118,99,51,116,149,161,
166,4,38,13,125,242,49,18,133,204,119,82,65,78,71,254,69,113,50,74,0,219,64,47,
2,176,16,5,16,11,17,191,58,131,62,44,123,68,171,194,87,71,60,0,118,61,109,25,
67,32,102,108,177,96,158,97,100,117,112,253,10,0,97,72,96,89,43,78,97,205,70,200,
163,174,75,114,118,121,112,32,101,209,64,49,18,187,38,56,3,187,47,187,38,84,114,97,
110,115,102,208,101,114,45,69,190,96,100,125,0,190,34,146,56,190,44,116,101,100,17,54,
52,190,47,253,190,46,56,190,47,190,47,190,47,190,47,190,47,190,37,157,186,38,45,184,
47,18,5,89,3,45,45,67,32,191,182,37,171,39,206,2,215,98,12,103,185,47,121,39,
3,191,185,40,6,19,185,47,185,47,185,37,49,3,105,48,1,238,40,174,34,106,32,113,
144,114,197,45,39,5,234,229,215,13,80,164,16,127,4,34,162,4,34,149,21,194,106,7,
3,179,245,18,82,43,85,110,115,117,112,208,112,111,114,116,38,0,116,230,20,188,32,127,
230,19,75,33,43,40,86,127,86,114,14,1,70,35,32,227,0,95,68,39,69,84,97,55,
34,245,73,32,47,255,32,35,222,79,31,47,31,47,31,47,31,46,229,23,192,4,189,209,
31,121,231,6,212,24,56,134,215,25,125,175,116,15,76,0,86,96,14,0,207,9,114,97,
119,95,48,98,111,100,121,213,1,52,164,43,32,246,52,161,6,30,5,95,124,115,216,163,
97,176,179,5,253,62,6,45,86,146,186,4,42,71,147,47,79,70,72,163,25,67,128,48,
52,75,150,14,0,51,48,52,255,115,17,33,1,124,10,104,64,147,79,239,1,126,2,106,
0,255,41,2,65,153,16,1,65,153,59,4,185,160,98,195,155,9,239,112,3,78,15,78,
4,30,3,33,161,64,165,0,53,5,239,42,2,164,6,152,208,174,8,44,129,6,6,240,
73,3,95,212,91,85,193,142,11,52,19,107,5,40,216,86,41,15,6,29,39,88,121,93,
50,192,58,32,82,101,124,106,101,46,192,75,48,220,32,48,49,215,48,111,251,92,240,179,
17,100,141,2,204,178,117,3,242,15,242,10,255,123,10,142,32,203,5,142,47,73,6,8,
23,18,27,27,32,159,149,22,23,9,168,41,19,25,206,2,54,44,4,0,0,55,44,32,
83,48,52,47,83,20,48,53,8,1,57,20,218,77,67,80,0,32,74,83,79,78,45,82,
80,40,67,32,50,121,192,43,115,32,69,114,240,114,111,114,61,76,65,167,0,12,17,29,
208,237,24,0,100,202,192,9,50,112,35,112,3,18,148,177,12,105,99,213,0,122,48,98,
117,105,108,1,12,224,99,112,95,97,114,103,115,32,95,106,115,111,110,157,154,112,97,217,
113,208,115,44,13,4,202,0,44,130,82,36,48,127,222,178,19,16,37,36,40,3,142,194,
52,4,46,22,115,168,110,112,114,68,208,102,44,17,44,54,3,240,44,34,123,125,12,83,
213,146,20,3,106,17,234,51,72,200,122,93,64,51,69,6,232,180,136,2,48,107,101,121,
115,139,145,208,192,56,93,2,59,145,5,99,111,117,110,116,61,100,48,44,233,0,115,61,
77,16,68,0,91,129,10,0,43,43,93,61,39,123,189,225,173,215,9,61,164,3,203,70,
42,171,224,123,12,5,128,105,115,115,112,97,99,101,133,174,14,112,206,32,202,66,74,9,
107,115,61,112,163,209,180,32,177,112,104,97,55,15,41,187,162,242,112,187,160,95,39,209,
13,115,6,92,191,59,4,143,79,81,181,176,59,2,73,89,107,108,61,147,70,16,112,45,
107,115,136,68,107,108,62,30,61,39,116,40,18,38,228,30,18,62,61,51,62,50,82,31,
82,19,77,20,217,36,16,0,44,107,152,115,44,107,97,81,28,1,107,108,70,16,211,50,
127,104,16,105,60,90,2,59,233,151,253,100,159,66,2,129,1,220,153,116,4,101,7,115,
91,62,2,230,93,42,1,110,0,43,49,42,135,135,31,135,28,219,109,1,86,18,61,86,
30,31,1,32,71,15,71,15,35,207,18,2,17,118,97,108,83,240,50,52,132,93,44,240,
0,91,50,54,48,8,0,114,118,8,0,48,52,22,16,106,4,133,16,34,17,106,0,123,
10,74,41,48,80,97,114,130,115,145,112,106,112,61,123,46,80,32,144,44,46,111,107,127,
50,44,46,116,160,142,61,102,144,103,144,15,18,106,112,95,110,32,12,115,101,123,113,186,
112,40,38,106,112,250,44,109,0,44,165,20,10,0,136,0,58,49,127,49,52,95,101,153,
240,112,43,6,39,1,118,101,9,42,6,101,41,74,30,112,61,106,112,252,46,112,236,15,
236,15,236,3,53,132,226,123,20,64,76,114,116,200,32,69,5,42,112,178,38,44,189,118,
44,110,117,41,55,2,34,32,54,4,110,255,99,103,129,15,129,0,42,2,91,110,224,144,
137,0,110,233,142,197,33,110,249,1,110,178,38,12,19,44,47,183,44,32,50,18,68,1,
44,87,80,173,17,110,146,37,251,117,41,37,1,34,134,17,96,64,83,17,22,9,79,2,
129,23,15,34,110,117,108,108,34,118,0,131,170,70,113,26,44,34,37,115,34,176,17,167,
153,32,112,150,127,1,48,93,15,32,45,240,130,191,220,207,243,2,37,3,89,0,135,180,
198,193,61,196,194,15,151,194,61,48,203,199,253,48,98,101,114,61,159,206,197,152,1,203,
194,202,204,192,195,61,61,31,0,31,25,66,12,0,47,29,198,15,198,4,108,108,100,252,
34,44,103,3,83,0,8,38,177,165,191,240,117,1,223,226,34,142,47,142,47,142,47,124,
0,125,100,116,61,15,214,103,17,68,61,5,107,61,15,10,182,0,96,32,109,50,105,43,
195,80,54,100,45,10,1,140,16,37,12,115,58,145,17,55,66,63,34,44,34,56,58,34,
34,86,1,141,0,40,19,110,60,191,222,226,166,37,92,32,63,7,24,1,13,7,45,35,
6,206,60,23,94,59,97,234,38,110,59,109,2,116,69,1,228,96,41,32,98,114,101,97,
107,249,25,69,43,43,42,52,221,95,148,63,148,63,84,6,31,76,29,24,2,123,2,27,
13,223,105,125,39,59,111,14,4,18,52,42,4,91,195,125,243,122,237,113,119,192,114,105,
116,101,95,97,102,32,112,17,190,102,48,240,12,73,180,194,237,52,215,146,83,22,0,0,
101,100,66,117,100,103,101,116,239,30,1,7,1,211,33,35,4,115,226,224,59,210,238,5,
221,16,2,60,59,1,37,2,38,4,119,35,0,120,2,238,40,112,1,124,243,41,1,44,
40,1,76,176,11,1,53,193,20,119,141,243,123,106,50,194,247,73,78,120,84,82,41,170,
1,102,240,61,241,16,26,32,95,44,19,101,0,53,185,18,53,145,1,43,120,199,119,83,
21,17,200,3,95,114,225,160,114,5,144,101,133,93,145,40,20,3,44,32,51,44,182,16,
240,110,116,54,52,45,0,153,4,84,31,84,17,167,65,17,83,17,13,32,100,95,106,145,
95,115,149,251,92,23,62,149,95,90,25,11,148,122,20,99,31,133,1,5,177,18,42,80,
5,95,101,120,99,101,248,101,100,101,82,0,67,4,84,2,103,21,18,3,255,175,195,142,
18,75,149,32,2,42,5,169,26,44,3,246,240,111,112,16,210,152,247,3,67,16,109,45,
0,38,22,109,136,97,105,110,198,48,95,109,115,37,20,251,173,20,38,1,60,55,227,176,
18,174,14,124,0,19,14,219,249,229,85,182,51,193,17,40,64,117,225,160,172,161,80,102,
100,32,112,3,0,61,84,0,46,163,7,2,73,17,46,101,118,139,16,115,13,0,64,80,
79,76,76,73,78,17,0,114,153,18,6,48,32,113,113,115,16,112,114,13,0,137,67,1,
40,38,66,0,44,32,49,203,19,19,186,208,169,0,62,32,70,32,95,77,65,168,88,32,
63,9,6,58,234,1,41,206,4,255,61,1,205,15,205,15,205,15,205,13,77,4,203,47,
203,47,247,212,201,173,224,48,33,99,169,19,62,53,184,17,99,33,249,61,50,38,99,213,
0,238,69,96,15,96,15,96,12,255,55,3,230,3,199,72,44,47,255,229,34,32,194,228,
216,243,238,48,234,71,15,209,219,36,91,44,2,146,64,55,0,250,99,47,10,110,47,0,
104,4,125,3,166,36,181,17,255,146,80,135,39,5,192,254,180,169,84,86,6,57,128,10,
225,255,75,3,123,15,36,3,89,215,207,15,207,8,25,251,30,93,3,37,240,189,97,114,
112,99,95,110,111,240,116,105,102,105,83,224,78,208,26,218,113,0,127,8,174,172,35,6,
1,231,50,16,160,23,36,184,33,114,207,148,33,21,160,164,33,17,160,119,115,7,161,194,
20,246,42,194,145,220,2,123,66,110,26,1,204,161,51,9,179,169,2,60,241,118,50,24,
49,40,1,44,15,2,89,196,64,104,111,44,50,19,7,105,15,12,114,192,101,115,95,111,
114,95,144,3,23,8,247,195,212,19,4,152,13,125,247,162,54,69,211,0,212,134,240,107,
91,54,52,118,17,219,0,240,175,240,166,252,32,107,180,67,248,113,247,127,220,8,198,34,
119,7,62,58,16,29,8,16,16,31,194,133,118,193,44,32,158,34,189,20,99,227,216,242,
226,179,101,114,55,225,223,171,9,68,20,238,130,181,15,1,193,114,183,6,11,0,247,168,
179,59,165,27,1,34,128,240,103,0,170,0,116,110,191,160,22,49,100,111,147,170,12,177,
19,169,13,109,141,210,239,168,13,221,20,172,15,172,4,109,170,6,204,64,38,0,22,10,
104,5,24,0,34,201,41,115,47,109,224,101,115,115,97,103,12,177,185,1,182,177,67,42,
15,42,4,112,114,111,103,51,32,115,255,229,5,230,15,119,40,234,15,234,7,96,35,234,
8,215,5,159,121,36,179,145,9,57,130,194,15,6,91,39,121,15,7,181,41,121,3,127,
37,115,107,105,112,95,233,173,160,117,101,26,19,49,168,175,254,173,165,4,62,105,140,23,
61,54,91,7,40,8,19,16,117,108,158,116,44,4,22,40,27,1,92,48,111,114,71,10,
255,117,58,171,15,171,15,7,171,49,79,23,17,90,81,116,161,254,123,20,54,239,87,102,
83,39,7,192,50,39,6,139,83,255,36,0,189,191,106,9,29,4,70,8,91,80,151,17,
219,36,247,9,4,254,20,13,0,33,51,20,10,5,246,7,113,193,247,51,159,51,144,34,
0,112,103,32,202,32,7,17,123,34,254,115,58,159,58,159,58,144,52,159,52,159,52,159,
52,153,104,102,111,114,27,130,32,124,1,68,130,59,147,10,4,209,128,49,54,12,4,43,
43,96,152,251,67,150,54,1,114,165,113,254,159,254,146,191,1,185,6,231,178,5,164,5,
158,15,32,38,147,1,220,80,150,175,175,150,175,150,161,46,3,129,146,99,128,75,114,124,
116,254,33,205,111,205,103,154,4,157,226,44,127,229,3,5,0,31,42,123,48,38,121,113,
207,30,196,32,105,100,97,1,90,192,101,110,118,101,108,111,112,60,101,40,81,207,11,0,
8,18,100,165,101,120,192,112,101,99,116,101,100,53,32,186,20,0,114,101,113,117,105,114,
101,95,241,120,64,116,111,95,117,81,104,127,104,127,104,127,63,104,127,104,127,202,5,23,
52,89,119,50,21,50,48,255,77,127,77,124,5,64,19,11,253,50,72,119,54,137,15,49,
5,52,16,114,49,1,78,85,76,76,44,255,18,3,197,240,16,4,179,15,131,127,131,127,
131,127,32,111,127,131,127,255,10,116,15,128,126,40,24,125,122,224,9,118,255,68,49,36,
1,148,127,148,126,255,85,107,23,106,10,179,127,255,219,15,169,127,169,127,169,127,102,10,
237,30,195,111,29,111,29,191,10,105,19,192,80,8,217,37,105,100,118,199,77,0,112,177,
85,34,102,114,97,44,65,39,36,24,111,118,102,106,155,213,7,110,117,109,136,98,101,114,
220,2,99,116,95,77,0,253,224,3,38,79,0,5,0,70,1,6,0,63,0,225,2,255,
85,2,42,177,79,0,6,0,115,1,225,0,84,56,235,14,191,209,104,3,122,138,111,138,
106,145,18,232,25,101,232,31,231,210,143,24,123,2,134,61,61,131,27,65,12,62,127,255,
82,53,137,127,137,125,152,25,156,52,130,0,151,33,246,63,207,15,18,193,54,193,213,161,
55,118,115,15,3,158,51,254,118,32,127,139,127,139,127,139,127,139,127,139,122,90,83,255,
103,15,147,55,132,113,5,161,186,44,18,5,225,16,10,0,95,54,23,23,5,233,3,0,
26,148,84,114,111,208,61,239,83,16,13,2,39,241,243,3,45,13,23,105,101,40,0,7,
162,208,196,83,73,10,109,101,109,109,111,252,118,101,169,96,145,80,54,6,10,0,39,0,
212,97,28,102,91,9,0,158,215,18,51,111,117,110,238,100,231,83,25,55,20,3,116,31,
0,140,198,20,5,28,99,97,163,114,19,10,226,2,95,102,108,124,97,103,25,13,43,96,
248,48,101,55,66,104,114,255,67,111,67,111,67,107,50,0,135,21,10,0,200,20,78,33,
124,123,10,15,2,20,88,42,14,188,95,188,89,114,223,189,95,225,78,71,0,74,16,191,
87,114,192,95,122,15,127,194,95,42,2,174,15,51,5,121,126,24,200,124,1,34,1,24,
2,99,111,108,86,101,114,115,243,67,128,182,205,112,118,201,13,225,25,183,207,216,5,102,
112,216,64,216,4,112,118,185,90,25,1,34,0,50,48,50,52,45,49,49,45,244,48,53,
191,95,59,194,144,68,41,188,94,211,15,3,211,12,84,32,97,98,105,108,105,116,252,105,
101,156,205,117,40,67,65,81,23,70,76,157,42,191,70,68,100,31,100,16,254,20,22,46,
61,18,99,7,34,215,0,243,40,31,40,18,99,1,39,99,1,47,104,7,191,68,243,131,
4,3,47,250,31,78,85,96,0,34,122,50,157,163,84,123,73,2,146,57,8,22,33,61,
6,28,253,185,57,61,5,19,248,67,89,109,202,1,89,108,188,15,57,99,2,61,61,32,
18,33,83,214,40,43,43,255,125,0,109,81,50,90,115,21,254,31,254,31,254,22,37,67,
240,73,110,102,111,252,31,68,71,254,31,254,30,143,110,70,0,47,106,23,246,66,110,97,
109,215,16,240,101,101,110,61,175,68,55,0,78,49,19,8,91,42,47,42,42,115,42,47,
42,45,115,42,39,115,191,42,47,109,31,42,47,42,47,42,42,96,1,34,202,1,191,42,
34,179,56,24,2,210,4,70,37,248,3,42,224,1,71,33,16,40,7,64,8,63,32,38,
24,22,32,56,58,32,38,20,25,12,165,63,33,91,50,124,53,54,250,4,79,3,87,79,
3,20,46,2,44,151,19,165,12,1,91,67,33,71,3,48,93,231,10,255,76,2,183,35,
64,41,188,47,188,47,78,31,188,46,102,26,255,188,47,40,52,0,23,166,2,1,24,193,
95,232,40,192,148,227,235,47,235,44,105,115,69,89,154,232,41,71,119,247,219,47,100,123,
131,154,110,92,2,143,1,56,64,24,0,232,34,44,52,221,155,52,42,15,42,0,228,34,
224,34,44,53,41,33,9,172,49,79,116,21,255,140,173,32,150,153,127,138,150,132,54,139,
158,41,7,140,147,63,41,6,141,159,141,147,55,3,98,31,98,16,40,33,255,230,109,56,
107,14,4,63,86,15,4,48,67,212,11,107,249,1,92,252,117,110,119,114,97,112,95,160,
116,101,120,116,95,206,1,101,24,192,231,94,255,115,0,46,254,61,123,140,32,36,1,228,
128,253,224,34,125,191,218,154,35,153,38,25,254,40,7,196,50,7,164,72,10,195,145,1,
91,56,49,57,50,60,93,61,247,114,185,69,36,100,182,72,107,101,254,121,183,69,182,79,
112,193,32,0,175,53,10,0,181,79,191,178,8,177,8,176,79,55,184,40,198,90,0,34,
55,20,239,149,70,30,1,109,52,78,7,91,0,27,22,71,52,28,135,51,31,129,15,241,
84,116,121,112,101,236,85,255,137,177,50,17,232,90,45,31,212,244,43,31,43,22,41,22,
255,39,31,165,15,39,31,39,31,165,213,173,1,255,118,226,19,116,91,49,115,83,40,27,
1,113,95,146,4,116,181,146,5,116,196,154,116,82,0,240,0,34,166,10,255,19,19,38,
133,110,84,132,9,49,2,132,134,207,210,19,1,255,124,15,124,5,28,0,127,6,11,0,
21,27,118,23,114,13,255,247,239,223,95,80,31,220,93,102,24,218,94,9,140,71,5,238,
33,75,22,219,9,71,7,93,71,12,147,101,177,15,159,177,15,177,15,177,15,177,15,131,
88,40,33,117,106,227,144,64,82,72,111,98,106,83,66,114,18,84,79,251,30,0,82,35,
42,9,0,40,164,182,21,183,9,29,0,31,184,15,65,7,163,2,65,2,75,36,108,101,
110,25,217,19,62,61,230,66,125,235,99,112,121,231,124,226,7,35,45,8,43,49,75,0,
88,95,88,86,32,115,116,100,105,111,172,80,108,108,154,40,31,64,115,67,80,85,83,105,
110,100,32,60,116,104,117,176,21,8,196,81,17,11,97,114,218,103,133,243,95,34,112,119,
0,44,242,51,22,2,82,105,116,240,97,119,29,2,44,61,83,117,1,180,32,104,97,110,
100,115,104,97,16,107,101,44,10,72,8,102,105,101,0,108,100,115,91,77,65,88,95,128,
70,73,69,76,68,83,93,11,2,128,73,68,69,78,84,93,44,173,2,3,34,2,252,80,
117,110,116,44,10,83,1,52,0,101,100,66,117,100,103,101,30,116,3,97,7,1,153,0,
147,2,111,117,116,102,95,21,105,15,1,115,122,153,4,43,4,95,0,101,120,99,101,101,
100,101,100,1,153,4,42,100,101,97,100,108,105,220,110,101,24,6,32,133,47,12,41,65,
14,99,247,191,46,1,71,15,91,15,50,12,79,4,37,8,112,101,112,254,100,23,4,34,
32,135,195,89,15,89,15,89,1,129,180,29,30,36,51,237,49,198,67,231,0,95,101,115,
250,99,205,64,48,82,16,162,18,14,2,96,224,15,0,224,102,108,105,115,116,94,162,140,
251,219,17,249,38,0,97,112,111,70,5,35,78,5,104,182,16,5,15,144,92,69,2,15,
45,92,21,33,98,117,105,247,212,16,136,33,73,38,40,83,46,171,6,107,6,16,5,7,
107,12,17,167,47,32,110,61,115,110,112,29,176,0,116,46,7,63,15,23,160,37,115,34,
15,97,4,115,8,144,176,18,14,58,32,34,123,164,125,34,220,51,110,60,244,178,40,98,
35,240,41,110,62,61,153,14,151,8,144,143,145,6,127,64,71,219,79,219,68,72,7,217,
72,194,69,102,9,125,81,176,160,114,32,40,252,1,105,196,16,48,153,68,64,32,60,55,
57,16,0,43,43,123,21,24,105,32,62,6,177,155,162,97,116,40,59,255,18,14,16,44,
13,16,203,4,18,2,41,32,126,45,126,69,15,6,83,64,71,64,55,10,192,52,105,15,
73,32,61,15,61,15,101,80,110,116,54,52,225,179,146,108,108,95,105,184,33,29,74,128,
16,30,50,113,16,213,0,188,34,122,160,91,49,53,254,51,135,112,219,18,80,1,74,209,
224,21,30,0,119,6,1,11,0,41,44,10,34,123,92,34,1,188,17,114,112,99,92,34,
58,92,0,34,50,46,48,92,34,44,92,8,34,105,100,14,0,37,108,108,100,65,11,0,
109,101,116,104,111,15,1,92,29,246,243,47,139,1,37,2,95,112,97,109,115,111,25,0,
69,0,150,193,51,1,115,23,0,182,16,117,30,109,67,144,26,1,16,2,169,16,121,117,
95,11,252,3,72,2,37,6,0,125,125,92,110,0,34,44,10,40,108,111,110,103,250,32,
4,1,41,228,4,53,57,147,39,24,19,41,51,221,216,2,60,187,16,93,41,20,2,62,
238,0,224,7,231,98,59,240,17,175,80,105,112,31,224,128,16,240,65,223,12,4,85,3,
12,1,22,32,20,2,41,230,225,118,203,143,34,6,56,5,35,5,0,144,108,111,115,58,
6,55,52,225,246,160,18,10,49,18,1,105,136,125,10,52,112,105,237,176,32,5,0,229,
65,111,114,236,107,40,218,4,17,1,60,120,211,85,15,85,15,255,18,5,204,6,38,8,
19,6,39,1,171,203,105,5,227,213,16,100,117,112,50,105,8,44,32,83,16,84,68,73,
78,100,96,76,69,78,30,79,80,0,31,2,79,8,32,2,79,85,84,127,33,6,172,15,
172,15,152,15,172,15,172,4,54,118,118,42,91,104,82,32,198,196,41,113,119,78,85,8,
76,76,32,127,80,101,120,101,99,120,118,112,40,24,7,53,1,66,0,236,80,105,224,116,
40,49,50,55,71,50,158,15,119,15,3,174,49,11,115,116,111,116,97,108,95,207,5,144,
157,17,15,128,252,98,105,110,111,64,181,16,224,98,121,116,101,115,155,107,147,58,79,17,
0,47,42,32,87,97,118,101,32,0,72,32,40,83,48,57,41,58,0,32,70,117,108,108,
32,77,67,8,80,32,50,71,96,45,49,49,45,0,48,53,32,109,117,108,116,105,130,45,
149,18,105,110,105,116,105,93,0,0,122,101,32,45,62,32,110,111,48,116,105,102,105,54,
64,217,240,115,47,141,27,7,100,28,1,131,55,32,42,47,40,19,195,33,1,173,0,113,
91,53,49,203,34,232,33,191,250,60,34,5,255,54,16,5,4,79,4,75,49,1,75,7,
140,7,1,78,218,226,99,111,108,86,101,124,114,115,184,0,74,3,237,6,46,2,31,112,
97,168,98,105,108,66,0,101,52,2,125,19,1,132,108,105,42,64,73,110,102,111,72,74,
192,92,34,86,65,89,85,53,2,1,240,15,80,6,56,67,57,67,32,1,95,86,69,82,
240,83,73,79,78,51,33,112,152,65,18,222,1,255,3,16,222,15,222,3,213,8,112,31,
112,20,108,0,106,0,3,143,36,50,20,115,112,91,50,48,52,198,56,235,192,45,36,105,
114,95,109,19,41,32,11,50,98,157,73,33,181,113,119,114,105,116,252,101,95,61,161,13,
55,174,145,147,21,194,69,57,1,159,106,144,209,134,182,44,66,63,202,36,107,105,90,0,
3,207,48,150,48,73,71,75,73,76,76,195,14,16,98,244,119,97,105,116,25,0,29,3,
13,51,49,44,241,49,97,64,32,38,38,32,32,101,114,114,110,111,4,65,69,73,104,78,
84,82,112,0,125,38,76,68,97,49,255,217,0,196,1,14,49,254,2,35,16,229,128,128,
113,55,18,38,115,140,9,213,6,115,112,106,45,115,112,199,71,128,131,165,146,158,44,32,
38,71,19,226,85,94,49,93,82,66,17,124,1,122,50,97,68,16,101,224,110,118,101,108,
111,168,82,103,15,103,7,254,49,68,96,47,128,162,86,73,31,73,31,73,31,73,31,31,
73,31,73,31,73,27,201,1,23,0,45,51,41,249,172,112,45,51,173,112,130,87,28,47,
28,38,193,38,223,222,0,25,131,17,6,70,22,64,241,10,67,15,67,6,255,91,42,67,
1,91,47,17,31,17,31,17,31,17,31,17,31,239,17,31,91,43,126,15,110,35,50,110,
47,110,47,110,39,255,198,198,191,196,97,47,97,40,215,87,177,102,236,10,121,35,254,50,
52,38,251,15,251,15,251,15,251,15,13,41,223,0,255,13,47,147,184,22,47,210,31,210,
31,210,31,210,20,194,15,255,230,31,249,1,214,15,214,15,214,15,210,31,210,28,86,4,
241,80,120,43,32,49,79,0,173,19,100,178,225,164,184,114,101,109,249,16,229,212,12,0,
97,206,48,224,110,103,95,109,115,225,213,157,20,38,0,255,91,81,158,31,219,15,194,37,
212,15,63,0,136,239,46,239,155,46,236,237,6,51,237,1,150,48,117,99,194,144,128,111,
108,108,102,100,32,112,3,0,141,168,129,46,7,2,162,42,46,101,118,12,177,129,22,0,
80,79,76,76,73,78,17,0,154,114,18,6,48,195,129,248,33,112,114,13,0,185,76,1,
40,38,75,0,193,66,163,193,41,241,2,116,62,32,113,16,95,235,240,53,32,9,5,58,
253,50,17,41,54,165,61,0,21,31,21,31,21,31,21,31,191,21,31,21,31,21,31,21,
20,140,4,194,162,98,240,16,254,107,84,144,39,116,34,113,2,33,192,63,192,48,23,32,
255,36,39,205,53,6,209,3,0,182,58,96,1,94,115,96,6,29,93,41,61,109,231,193,
99,180,155,109,101,109,24,99,104,114,129,2,53,66,39,92,48,254,39,111,193,96,6,251,
49,90,162,120,96,181,44,91,192,233,150,3,59,10,63,4,91,33,7,166,161,76,1,71,
87,79,6,49,214,38,99,111,114,200,240,101,16,116,114,105,99,215,36,44,32,51,27,233,
19,5,49,41,234,10,128,115,115,116,97,4,116,117,42,34,59,10,100,111,117,246,98,79,
48,218,161,95,144,21,25,0,74,4,163,49,1,9,3,45,62,104,97,115,95,109,160,97,
120,95,114,116,38,96,63,22,6,137,197,22,109,115,64,32,110,111,119,96,49,130,41,222,
0,53,48,48,48,46,97,0,249,27,242,59,59,72,33,162,195,38,33,236,18,47,42,2,
38,149,3,44,32,87,78,79,72,184,65,78,71,152,20,44,5,201,32,105,75,16,255,159,
20,25,8,73,74,106,16,73,68,102,220,151,6,114,16,255,235,10,223,47,148,95,189,79,
189,79,189,68,235,47,235,47,35,235,47,1,77,116,105,109,166,96,101,99,232,32,115,108,
2,65,48,187,48,76,16,0,0,2,76,218,48,110,97,110,111,115,108,128,101,101,112,40,
38,115,108,148,3,15,217,19,40,161,156,42,44,161,40,87,73,70,128,69,88,73,84,69,
68,40,96,19,10,41,185,1,87,18,1,83,84,65,84,188,85,83,22,6,237,49,27,1,
163,40,62,236,0,253,241,238,101,86,65,65,159,65,145,58,126,127,246,218,194,93,51,231,
40,68,1,111,4,234,204,63,91,2,117,0,110,119,114,97,112,95,116,101,232,120,116,95,
134,176,116,219,64,93,6,233,85,238,58,138,0,248,1,26,208,61,0,15,0,15,0,15,
3,0,15,0,0,10,42,32,55,46,32,128,65,84,79,77,73,67,32,139,224,0,71,84,
72,45,80,82,69,70,0,73,88,69,68,32,67,65,67,32,72,69,32,38,32,5,0,67,
75,12,80,79,247,16,143,208,49,50,58,32,0,69,88,80,73,82,89,32,69,32,78,70,
79,82,67,40,0,79,78,128,32,66,79,84,72,33,41,78,0,127,99,15,0,15,0,15,
0,15,0,1,162,209,177,17,105,132,99,32,67,226,99,97,99,104,63,16,145,173,16,101,
114,40,59,241,32,42,127,16,1,2,117,42,101,120,112,105,114,121,31,208,163,15,1,7,
1,99,48,199,17,99,111,117,143,12,96,227,113,138,193,156,33,91,49,50,132,193,165,48,
130,102,220,48,115,40,21,1,44,12,180,57,45,50,44,102,16,39,174,228,31,212,108,61,
135,188,32,9,81,51,2,39,92,110,39,17,96,121,74,2,110,108,50,12,45,2,218,68,
60,2,112,162,61,52,2,42,101,61,205,33,59,87,50,0,61,48,59,108,111,110,103,32,
21,4,2,120,92,1,116,202,97,112,44,38,56,101,44,49,86,101,129,51,231,32,101,61,
4,61,112,7,1,42,101,33,61,39,228,32,39,10,1,120,60,169,48,170,11,14,20,194,
61,28,86,120,59,112,61,23,0,162,66,19,228,226,117,0,105,60,25,18,59,105,43,134,
43,77,130,102,0,42,112,43,43,87,6,0,33,105,115,100,105,103,105,116,0,40,40,117,
110,115,105,103,110,227,203,48,197,1,41,42,112,26,30,200,5,40,6,61,209,7,110,209,
3,196,240,210,15,210,11,110,62,112,83,73,90,69,160,113,94,13,204,18,91,248,105,93,
61,160,103,206,2,68,150,88,16,103,20,11,90,65,52,41,115,13,179,98,108,111,98,194,
40,230,233,112,97,116,104,0,160,36,2,128,104,101,99,107,95,116,116,99,64,159,27,3,
221,54,76,36,113,151,119,36,61,102,4,64,132,110,40,67,2,34,114,98,34,0,37,238,
102,184,13,158,37,142,16,59,76,4,120,160,212,96,81,119,1,111,107,61,212,42,102,30,
16,120,203,35,16,154,161,49,189,66,40,33,155,6,32,17,230,119,100,65,220,81,60,61,
40,0,33,2,43,0,70,60,89,117,130,1,111,107,41,87,1,102,19,44,134,199,1,49,
44,82,1,102,41,61,214,61,94,241,53,0,33,203,124,48,32,1,79,2,137,13,49,99,
40,42,1,69,79,70,42,2,250,102,167,16,111,156,0,181,20,96,2,194,116,52,0,230,
93,118,19,130,179,105,102,81,2,42,17,34,5,114,48,32,4,10,102,219,115,70,0,33,
20,111,15,221,96,172,31,186,179,173,17,95,97,116,111,254,109,234,112,180,31,84,24,13,
16,180,16,33,8,166,80,2,97,234,54,116,109,112,91,53,54,66,48,233,48,115,110,112,
114,54,0,102,30,40,18,0,244,230,11,0,15,224,34,37,115,2,46,9,0,46,37,100,
46,37,108,240,117,34,44,32,100,3,64,162,12,16,19,113,135,37,0,2,55,212,33,41,
112,116,104,86,34,224,115,101,108,102,40,72,161,24,36,48,96,243,26,35,103,2,34,119,
26,33,151,195,26,46,14,36,191,147,128,220,145,168,228,190,2,30,38,158,129,102,184,4,
1,141,32,34,37,108,108,100,32,37,80,122,117,92,110,166,0,40,98,54,41,15,8,21,
75,1,248,112,184,113,38,38,10,40,254,102,76,18,83,2,19,178,30,1,160,96,0,114,
42,3,193,37,2,102,108,117,115,104,152,16,5,180,97,118,33,102,115,121,110,5,32,24,
128,110,254,111,25,0,26,4,201,3,200,22,234,212,166,2,238,37,139,233,1,33,33,123,
96,177,111,118,101,99,18,6,59,20,92,193,115,114,101,110,97,109,127,32,2,114,19,79,
5,58,15,58,10,15,5,161,1,95,204,112,97,69,0,226,128,105,114,139,50,29,130,193,
36,112,69,110,100,112,111,255,149,150,32,64,115,32,111,110,108,121,74,0,117,68,115,97,
3,161,97,102,116,150,112,97,164,99,107,44,144,108,101,221,144,100,242,224,128,108,105,118,
101,114,121,46,118,109,49,24,0,116,97,95,72,2,110,0,116,104,102,40,34,70,30,70,
99,97,194,0,132,42,105,50,114,16,11,117,114,25,96,148,36,104,101,16,120,91,54,53,
147,33,104,97,50,164,53,54,252,48,120,40,228,36,117,179,0,106,56,188,97,41,48,0,
44,18,36,59,1,44,127,36,0,228,244,78,80,203,37,131,1,123,1,193,32,47,163,14,
18,171,3,118,50,95,210,32,118,12,2,156,34,44,139,1,61,3,57,20,110,62,140,130,
29,73,86,60,66,0,137,56,99,1,113,117,101,226,117,237,0,101,110,100,70,225,128,0,
132,63,63,221,15,27,95,27,88,255,33,127,4,42,99,61,69,0,78,79,69,78,84,63,
48,58,127,109,145,71,3,26,113,23,115,88,23,83,96,3,214,59,181,155,1,102,178,96,
100,21,1,20,3,117,141,114,195,39,21,205,164,40,40,110,61,186,48,79,1,52,40,38,
112,114,38,39,17,200,32,62,61,52,48,41,233,97,40,0,84,28,2,48,44,201,12,22,
41,41,131,145,105,110,175,161,226,9,10,113,183,114,59,93,3,105,115,115,112,12,97,99,
101,0,22,124,113,41,41,113,28,43,43,5,49,106,160,147,2,113,41,62,12,51,54,69,
82,16,0,110,99,109,112,0,40,113,44,34,79,80,58,34,4,44,51,104,50,113,91,51,
53,93,137,185,96,32,39,57,0,61,51,54,59,2,1,43,9,68,69,76,84,65,32,34,
180,44,54,90,1,61,31,14,38,33,117,124,16,41,74,2,117,108,74,4,123,35,19,49,
59,149,67,195,125,50,178,40,199,86,124,124,141,16,185,33,1,38,38,220,80,7,80,23,
16,41,50,3,107,139,17,58,96,101,2,147,59,53,1,237,53,33,255,57,16,36,6,132,
53,15,1,197,93,153,180,47,49,59,56,175,65,46,113,131,66,16,106,0,107,189,51,61,
98,0,39,222,63,222,58,67,47,78,84,128,13,97,112,61,185,33,95,65,2,53,227,190,
47,16,9,107,101,6,121,206,45,15,10,98,111,100,121,44,33,11,71,44,111,102,102,96,
162,116,97,198,114,85,162,247,47,44,34,97,248,82,229,117,194,102,89,114,115,101,101,107,
77,80,110,32,0,83,69,69,75,95,69,78,68,87,241,1,210,18,50,80,123,80,3,61,
154,64,108,250,108,116,81,59,56,0,19,3,180,32,196,16,38,3,7,77,1,17,102,74,
33,37,115,32,37,115,47,4,2,21,97,203,1,165,2,63,58,37,58,34,246,34,38,34,
197,1,41,250,51,241,86,126,0,153,3,255,237,91,149,5,182,3,0,41,125,1,233,83,
196,118,64,6,19,173,31,140,83,85,110,219,128,32,116,104,157,122,241,99,120,0,102,80,
181,96,99,107,59,208,1,148,81,111,117,114,32,102,105,110,30,97,183,21,77,48,180,19,
253,48,110,32,98,170,101,13,100,100,152,94,114,36,176,98,195,80,255,232,31,232,25,172,
19,171,22,154,50,102,17,106,39,129,44,39,207,15,207,7,127,66,100,61,231,23,79,95,
64,87,82,79,78,76,89,42,51,100,79,135,176,227,123,0,38,237,224,110,99,6,49,102,
110,100,215,80,140,1,123,27,100,116,22,110,20,100,47,111,31,52,151,85,16,138,208,32,
168,208,58,32,70,65,37,146,197,0,105,102,105,59,16,69,128,84,97,103,32,43,32,66,
237,16,151,49,211,143,48,162,208,69,171,96,110,103,250,96,1,227,16,103,116,104,45,112,
114,101,216,102,105,120,47,0,245,17,33,106,223,53,180,120,104,116,116,161,225,90,2,91,
31,45,184,101,248,116,97,103,15,118,12,1,20,243,77,183,67,49,127,31,5,12,1,79,
191,79,191,52,159,79,191,79,178,115,56,91,50,93,83,191,83,185,36,1,44,50,215,40,
82,68,187,67,180,115,168,160,60,183,4,18,6,88,49,93,60,170,4,250,167,123,183,149,
101,183,34,0,78,177,57,1,44,77,145,12,3,49,136,0,243,127,186,25,18,49,44,46,
1,129,178,8,1,248,18,251,161,183,27,17,49,67,2,33,2,17,162,153,144,164,185,189,
69,2,48,69,2,196,2,192,186,63,1,48,63,2,239,194,191,194,191,199,5,86,5,91,
84,1,165,180,78,5,254,91,76,1,185,182,58,0,244,4,53,227,48,1,52,227,7,175,
32,4,124,85,6,105,93,60,51,50,131,180,193,17,8,61,61,49,50,55,159,195,255,206,
19,154,97,24,199,220,98,10,81,7,0,139,20,79,7,255,72,197,27,0,63,37,173,6,
27,5,29,166,91,207,91,199,255,211,47,92,207,92,207,33,2,229,35,27,109,110,207,110,
207,255,110,207,110,207,110,207,110,207,110,207,110,207,57,63,110,200,101,126,34,61,162,50,
32,63,117,197,13,1,41,240,32,58,32,48,35,195,31,0,215,1,31,7,255,229,3,31,
0,153,207,153,204,157,207,157,199,2,50,163,205,255,143,3,248,176,42,33,176,196,102,19,
176,192,49,3,153,195,249,250,37,10,40,162,3,50,11,95,67,227,207,227,207,255,227,207,
227,207,227,207,227,207,168,207,227,207,227,207,227,207,247,58,15,227,207,86,127,42,173,0,
0,15,0,15,0,15,1,0,15,61,61,10,42,32,56,46,0,32,82,85,78,84,73,77,
69,0,32,69,88,80,82,69,83,83,0,73,79,78,32,69,86,65,76,0,85,65,84,79,
82,32,72,79,0,79,75,32,40,73,78,84,69,66,82,29,0,84,69,68,32,20,0,84,
0,82,85,69,32,78,65,84,73,0,86,69,32,65,79,84,33,41,127,72,0,93,15,0,
15,0,15,0,15,0,1,151,97,35,0,105,102,100,101,102,32,86,65,8,89,85,95,99,
0,95,67,79,77,234,80,252,32,68,242,155,111,37,64,118,160,107,160,12,101,112,74,49,
185,32,101,112,95,105,4,100,120,174,53,86,97,108,69,110,34,118,194,48,110,118,44,12,
1,117,101,131,195,212,217,52,114,114,95,98,117,201,32,159,38,53,15,0,97,64,54,48,
101,15,108,95,40,224,248,105,102,121,103,15,103,15,103,15,103,15,103,15,251,103,5,74,
177,114,102,2,9,0,101,15,101,15,101,15,121,101,11,35,101,97,32,107,10,103,2,161,
48,114,31,10,90,16,1,107,15,107,0,6,179,114,121,95,191,98,112,194,145,123,15,123,
15,123,6,78,224,102,186,47,15,0,15,0,15,0,15,186,40,57,46,32,72,96,65,82,
68,69,78,148,32,195,37,40,0,82,48,49,45,82,48,55,44,0,32,82,49,50,45,82,
49,54,96,44,32,83,48,50,4,1,18,0,83,64,49,48,45,83,49,52,8,1,57,229,
4,0,50,28,1,50,56,188,47,0,15,0,15,195,0,15,188,41,116,121,112,101,189,33,
71,80,24,117,99,116,39,97,82,18,70,108,111,0,119,65,83,84,32,42,97,115,16,116,
59,10,83,55,16,101,100,66,252,117,100,254,80,81,96,7,2,107,163,92,37,139,235,103,
223,131,15,64,22,12,107,112,37,66,163,84,108,239,103,176,235,98,152,16,16,147,105,163,
17,36,1,9,2,145,96,114,51,48,52,13,3,102,97,7,80,135,202,208,225,162,11,0,
95,99,111,100,110,147,0,32,97,116,116,101,109,112,116,2,115,165,244,114,97,119,95,106,
115,192,111,110,91,56,49,57,117,145,20,2,65,228,17,109,115,103,91,49,253,97,10,0,
125,32,87,111,114,107,101,114,248,84,97,115,135,112,109,41,25,226,164,50,214,64,88,121,
108,111,1,144,194,3,83,18,0,68,120,101,99,108,86,209,124,218,106,1,96,113,74,129,
7,0,80,114,111,112,32,112,4,0,0,115,91,77,65,88,95,70,73,64,69,76,68,83,
93,59,164,1,110,195,152,128,137,5,91,49,50,56,133,0,76,129,11,61,1,64,81,115,
137,32,111,112,95,111,192,98,106,101,99,116,40,21,1,133,176,196,45,62,2,128,108,100,
115,10,7,245,0,16,117,110,116,44,98,2,44,38,110,64,44,78,85,76,76,44,81,0,
44,127,193,116,10,0,42,240,87,123,29,145,53,18,129,0,102,210,60,74,12,59,102,37,
144,123,250,2,59,243,223,52,3,51,5,78,147,75,147,153,194,114,214,241,153,7,216,91,
102,93,140,3,59,144,46,218,208,33,242,251,72,3,80,32,101,11,145,201,243,147,11,64,
102,36,2,97,8,151,118,111,105,100,96,17,125,16,119,37,160,18,40,17,3,97,114,253,
112,123,10,177,180,23,32,42,116,224,113,16,9,41,36,0,55,111,37,172,25,39,0,38,
175,0,200,32,45,62,249,89,1,115,91,8,4,183,33,30,33,49,3,229,208,100,99,101,
51,4,114,99,92,1,48,1,107,8,105,110,100,118,113,83,84,69,80,128,95,70,69,84,
67,72,41,116,128,247,13,224,35,32,49,2,40,90,3,76,64,85,1,18,2,167,135,129,
151,17,90,5,77,99,139,4,109,74,0,1,86,15,95,77,67,80,95,67,65,196,76,76,
89,6,109,99,112,86,15,86,8,135,160,64,47,64,92,211,83,116,114,105,183,48,32,115,
105,109,117,108,66,16,111,110,88,32,118,115,89,50,27,82,105,231,0,110,0,99,121,32,
97,99,114,111,115,0,115,32,66,79,84,72,32,72,224,84,84,80,32,97,127,0,119,0,
87,210,121,204,41,110,115,162,0,114,0,155,54,147,0,34,213,12,1,34,125,0,34,101,
0,34,79,52,235,16,252,91,50,156,48,64,16,74,166,218,241,74,165,11,33,221,74,162,
124,2,6,115,144,226,192,32,93,17,183,144,176,114,99,45,62,245,240,86,0,40,23,16,
0,63,32,109,100,45,62,99,111,180,109,109,153,1,58,246,9,3,19,116,161,32,227,9,
3,44,48,97,109,115,174,80,163,32,148,162,210,32,100,161,48,59,6,0,60,32,2,221,
41,230,32,222,33,18,209,116,114,221,225,162,4,190,42,217,177,9,32,45,80,165,13,4,
49,248,98,59,8,28,34,44,198,0,49,15,49,11,125,10,117,5,164,181,104,150,145,110,
118,49,97,95,60,54,52,34,2,63,20,230,64,42,144,91,53,136,49,50,93,33,0,123,
48,125,249,64,255,17,12,200,147,171,0,55,85,20,161,148,47,148,35,226,0,31,134,21,
90,3,165,6,14,3,140,19,47,37,115,1,23,112,107,95,37,48,49,54,108,240,108,120,
46,118,12,0,207,0,99,8,163,19,79,220,187,36,179,215,145,214,249,69,110,128,16,99,
194,101,134,193,105,114,121,32,121,32,113,114,204,112,111,146,17,11,193,115,32,180,16,97,
34,195,199,1,177,246,98,108,111,98,163,6,255,49,255,127,2,180,85,139,199,19,7,249,
160,249,0,153,95,74,48,242,44,38,11,123,10,202,5,51,96,201,33,94,65,127,188,165,
60,51,208,209,87,21,166,101,88,21,16,3,116,254,116,125,241,0,195,86,25,85,27,84,
28,221,0,84,21,255,11,0,83,20,95,5,84,31,84,25,29,31,106,4,28,31,127,28,
31,28,31,28,31,28,26,105,117,29,31,29,25,33,47,3,73,58,1,115,74,108,71,109,
132,112,32,78,16,69,86,69,82,7,32,101,99,117,40,116,101,115,251,17,108,92,65,32,
98,96,105,110,97,114,105,17,0,168,48,110,4,101,116,209,81,32,115,111,99,107,104,101,
116,115,22,38,33,77,131,252,0,115,132,101,114,111,0,99,97,108,108,222,1,127,22,3,
181,5,252,115,178,6,17,4,2,130,20,0,57,191,131,72,26,0,234,116,44,25,18,4,
175,17,71,96,16,155,159,0,103,1,32,100,3,185,0,99,101,4,144,126,100,195,160,72,
88,168,225,27,28,121,246,85,98,54,96,52,76,76,32,43,130,66,21,1,41,225,123,76,
32,42,32,50,33,0,142,212,230,12,220,98,121,41,16,231,7,236,128,115,236,15,236,15,
61,20,0,49,226,224,237,15,237,15,237,3,87,105,60,114,101,230,15,230,15,230,10,171,
6,99,111,122,114,141,96,101,98,97,171,9,151,160,174,1,59,127,172,1,123,149,153,1,
152,11,180,47,141,40,154,0,123,36,92,34,94,0,101,114,134,112,92,34,0,58,92,34,
79,82,68,45,57,0,48,52,50,92,34,44,92,34,12,97,109,66,17,23,0,49,56,53,
48,114,48,16,0,105,110,221,32,59,32,18,0,52,86,50,15,0,12,7,125,193,1,125,
125,240,115,220,101,32,106,17,95,127,95,118,123,139,31,114,47,63,133,31,133,31,114,47,
132,31,114,47,114,47,100,32,20,98,101,69,80,101,46,50,39,37,115,240,46,37,115,39,
95,97,253,102,252,103,166,31,29,180,146,98,26,208,173,129,87,146,44,32,100,251,14,9,
103,180,104,156,17,100,113,229,66,192,146,108,113,0,116,114,97,110,115,112,111,114,13,208,
16,34,113,128,94,16,100,105,111,34,90,41,54,17,48,149,65,193,32,109,8,147,33,249,
59,0,124,124,7,0,73,0,67,15,67,5,63,5,6,33,63,1,203,129,45,49,32,58,
10,127,89,6,102,19,229,120,215,127,215,113,232,177,201,2,104,247,42,129,1,183,217,125,
44,163,17,144,37,109,47,109,45,126,38,39,18,7,0,32,18,186,47,165,51,28,3,32,
142,123,237,21,255,31,133,54,54,59,32,0,47,131,0,47,0,35,82,84,84,32,100,221,
80,248,108,105,110,47,113,250,20,62,80,246,16,189,32,253,130,90,32,128,83,175,2,138,
15,138,15,16,65,138,15,251,138,15,138,4,66,120,64,132,46,137,15,137,8,4,33,231,
211,18,23,63,140,15,49,53,24,63,140,15,140,4,225,94,34,61,32,45,52,100,161,1,
49,12,33,3,130,4,166,65,115,69,114,114,111,114,127,72,194,162,1,31,53,137,161,45,
1,119,192,4,64,111,252,108,47,88,50,86,0,102,96,38,8,70,63,70,63,111,240,98,
58,67,249,224,151,145,117,32,115,156,158,115,120,97,118,101,30,32,146,224,188,210,22,11,
98,24,111,100,121,109,227,23,5,110,101,119,225,44,15,102,99,115,118,23,232,32,96,12,
1,224,73,68,69,78,84,242,150,177,51,13,128,191,136,3,202,55,237,175,237,175,237,165,
182,17,102,192,131,255,188,165,123,1,189,171,17,1,190,168,14,5,241,169,52,3,255,46,
191,62,15,62,10,96,159,72,154,98,24,77,6,19,8,255,84,148,125,134,172,168,35,1,
90,158,86,159,86,147,68,26,163,95,150,81,2,117,110,105,208,0,100,137,12,127,225,22,
149,6,18,7,133,193,234,22,31,12,18,1,41,197,199,146,40,115,7,38,38,33,147,159,
147,145,29,51,9,123,47,7,119,244,102,40,48,93,61,240,39,92,48,39,18,4,98,34,
18,5,165,146,241,159,81,97,120,95,197,64,223,0,163,17,215,32,188,114,121,123,132,251,
16,100,209,21,12,58,232,65,41,97,34,111,107,89,47,32,74,3,49,59,249,8,2,60,
61,94,5,15,2,88,39,61,116,207,69,255,167,64,255,176,76,16,65,127,41,79,65,91,
41,79,41,79,65,182,68,65,98,115,111,108,93,160,32,199,74,95,69,120,209,84,32,37,
100,37,32,12,0,147,236,63,198,161,48,49,192,196,118,101,183,192,131,51,5,1,16,99,
108,117,100,105,66,32,147,50,17,182,160,33,41,67,242,117,109,193,160,64,102,114,111,109,
32,116,74,32,103,255,203,126,202,175,87,143,21,31,21,31,87,143,20,31,87,143,247,139,
0,166,17,107,1,115,92,143,22,31,22,31,22,17,7,13,123,243,17,95,34,115,116,97,
116,117,95,17,1,111,64,109,143,109,142,50,1,104,50,130,110,27,90,160,1,16,116,252,
112,112,50,114,101,113,130,117,50,160,40,34,71,69,84,129,65,255,252,244,248,124,109,67,
134,56,158,1,5,5,114,4,245,119,188,10,38,158,3,108,87,38,22,16,5,41,37,130,
255,26,143,26,143,26,137,126,127,177,31,126,127,178,31,178,31,0,32,34,80,114,101,118,
101,110,253,28,17,32,2,193,177,29,130,127,151,143,141,15,151,143,255,141,15,141,15,85,
63,85,60,140,15,140,2,225,18,18,32,131,10,163,32,35,61,32,51,48,52,224,36,125,
120,17,95,14,0,100,233,31,51,145,88,78,160,33,255,235,74,17,8,234,68,47,63,239,
15,111,129,239,15,239,15,33,239,4,72,84,84,80,169,1,32,119,128,105,116,104,111,117,
116,32,8,100,255,206,48,148,0,47,48,121,0,245,13,29,48,213,207,76,47,205,213,197,
37,251,241,227,88,59,10,106,82,188,3,26,98,130,96,107,31,117,71,31,32,62,61,232,
32,50,48,16,9,60,173,0,120,146,48,1,63,154,137,48,16,245,255,245,255,116,64,249,
97,119,114,220,105,116,76,116,250,111,250,96,119,61,64,35,16,132,40,41,206,224,56,54,
52,48,0,1,255,115,49,88,55,83,9,210,15,210,5,55,98,54,101,182,2,49,48,244,
114,101,109,49,0,31,86,109,97,252,105,110,104,80,114,1,31,87,36,35,41,1,122,96,
255,244,1,237,47,237,47,253,31,253,31,237,47,237,47,44,87,135,47,114,250,47,202,6,
119,97,105,116,81,0,255,23,209,171,2,0,64,236,193,11,1,94,112,156,241,170,0,32,
99,116,32,116,105,55,96,112,101,144,99,32,115,108,219,145,32,48,169,128,53,155,130,40,
65,5,42,46,0,106,19,41,32,1,249,144,110,97,110,111,115,108,101,224,101,112,40,38,
115,25,80,119,1,75,146,241,90,19,33,111,107,16,63,18,31,128,191,18,31,193,16,61,
102,101,116,99,104,95,80,86,2,96,97,102,116,101,114,41,96,52,101,40,252,115,41,84,
180,81,177,39,104,94,185,80,111,180,3,76,40,99,172,37,221,48,99,107,12,4,41,255,
186,33,29,159,187,47,135,59,80,1,79,6,34,50,6,165,188,116,116,189,33,239,163,115,
39,151,130,121,122,68,128,99,104,107,95,97,100,100,123,16,127,233,36,190,3,63,9,1,
96,50,3,169,127,104,31,61,220,32,52,122,47,103,31,103,21,67,244,66,94,3,34,32,
120,65,111,102,32,58,240,103,101,53,109,79,10,176,55,98,223,112,73,48,111,109,244,105,
99,249,3,44,66,4,143,61,109,19,96,24,255,67,15,67,2,32,2,238,63,238,53,84,
11,4,93,145,64,4,105,99,6,131,112,111,112,117,108,34,97,93,0,101,110,118,194,16,
114,105,0,99,116,40,86,97,108,69,110,40,118,32,42,18,0,44,55,146,116,32,2,83,
220,16,68,101,99,108,32,42,119,217,16,19,4,100,210,42,65,83,11,3,38,17,98,156,
117,102,57,19,183,17,15,0,115,122,131,17,66,74,37,0,80,114,111,112,233,209,112,34,
115,57,216,93,59,32,107,129,112,99,255,4,0,156,135,94,97,60,0,143,136,249,17,106,
1,97,32,4,114,115,91,0,111,112,95,111,98,124,106,101,173,0,194,84,217,198,11,8,
43,179,44,255,116,3,20,32,101,1,6,0,93,4,130,16,175,5,168,4,247,169,1,43,
20,119,4,125,172,223,172,223,172,214,187,2,174,102,18,0,106,33,146,189,112,63,3,112,
63,0,15,135,1,9,0,136,183,120,16,99,109,112,40,193,28,19,112,93,46,107,101,153,
193,172,217,254,41,96,98,47,1,106,18,32,0,143,226,185,40,51,3,159,178,35,11,0,
193,99,62,240,61,244,118,97,240,0,199,82,11,86,20,249,18,101,116,40,238,18,69,2,
127,135,6,217,48,20,17,100,7,49,28,99,0,41,33,99,128,97,112,97,99,105,116,121,
111,143,255,72,21,117,80,23,21,108,108,19,84,29,2,106,15,106,10,240,77,105,115,115,
212,177,158,0,249,17,208,48,224,74,83,79,78,32,208,2,214,69,225,12,29,133,14,125,
224,21,204,131,70,194,83,49,48,161,70,195,83,101,114,105,203,64,122,223,48,149,249,0,
117,22,48,100,152,113,117,101,58,82,200,102,32,97,94,0,101,112,18,0,38,0,40,98,
108,101,185,33,111,20,0,116,121,14,112,139,5,255,68,4,32,114,32,112,105,252,112,101,
80,193,110,57,78,192,97,3,46,90,167,50,2,40,85,51,70,108,111,119,65,83,240,84,
32,42,97,105,55,144,63,112,52,212,18,191,10,3,138,64,119,54,11,0,119,52,63,6,
117,138,0,255,99,240,54,16,130,16,241,17,167,112,241,19,67,0,9,36,135,31,3,171,
86,195,0,109,97,116,95,0,18,123,161,3,32,3,44,95,1,4,2,100,1,225,40,105,
125,225,35,105,225,32,188,0,81,96,226,1,33,52,105,227,236,46,34,6,115,91,105,105,
33,201,0,138,1,159,72,150,31,11,110,56,29,101,236,4,112,111,214,195,227,91,2,12,
1,43,32,50,126,145,4,21,208,59,69,21,0,91,36,0,43,43,93,52,0,39,124,123,
39,190,8,224,56,123,15,234,61,116,18,102,146,107,132,61,102,107,131,54,102,107,130,57,
207,223,2,86,15,136,53,167,26,102,118,163,29,75,0,195,35,0,248,50,95,101,115,99,
117,2,83,0,3,11,2,75,81,86,65,76,95,83,84,98,82,250,0,54,52,93,45,89,
32,0,97,246,112,108,33,158,0,103,114,28,127,6,245,48,40,1,187,61,71,13,1,41,
180,119,131,89,20,47,102,67,33,239,63,10,13,2,63,15,99,17,119,217,0,44,22,61,
113,102,43,191,17,76,37,32,45,13,3,53,16,37,20,115,58,55,18,102,144,144,34,44,
34,189,144,144,34,13,0,167,4,96,3,145,3,119,174,16,150,48,148,129,250,19,40,21,
35,41,119,6,47,63,139,9,44,2,247,144,45,5,9,65,26,43,125,39,206,59,59,1,
17,1,15,2,92,48,43,32,59,76,15,76,70,45,102,235,52,234,1,114,117,110,95,93,
60,244,102,211,48,222,63,222,54,83,52,2,82,0,101,112,111,114,116,32,42,114,248,101,
112,44,15,36,217,51,217,131,123,48,251,59,157,2,128,116,21,2,44,10,160,48,101,105,
24,0,111,30,131,144,99,234,129,18,179,95,147,65,22,4,108,71,153,1,72,193,206,33,
100,111,117,208,65,116,114,48,241,241,111,119,82,130,167,148,125,5,41,24,32,109,107,6,
0,16,7,44,32,48,152,55,53,53,38,5,141,4,41,32,38,5,139,158,5,37,5,83,
159,0,101,100,66,37,243,25,40,195,59,10,71,196,67,192,116,40,38,79,12,3,160,112,
167,34,13,5,116,48,60,0,112,116,116,104,48,96,100,238,48,8,3,66,131,83,8,84,
69,80,65,128,10,87,111,114,0,107,101,114,84,97,115,107,32,238,116,4,0,28,11,139,
17,116,56,67,38,66,174,79,39,174,79,174,73,53,60,107,105,197,97,61,32,129,94,1,
95,70,69,84,67,72,124,33,3,35,15,35,6,77,67,80,95,67,65,195,1,192,212,79,
99,111,97,108,201,32,96,224,19,197,225,49,1,45,49,118,1,109,101,109,253,144,113,38,
204,3,188,3,165,48,119,192,97,52,240,7,246,41,28,16,38,10,46,98,0,216,0,5,
0,24,13,31,80,19,27,0,104,20,31,13,255,2,105,100,120,253,33,0,105,27,13,244,
22,28,0,11,6,36,14,242,20,255,35,1,10,4,34,13,116,38,35,0,11,6,186,84,
226,20,242,99,5,0,116,101,252,0,232,20,254,6,190,161,59,224,113,165,0,119,255,2,
41,32,93,10,41,32,38,33,35,148,212,113,48,50,212,115,74,111,24,105,110,32,38,176,
54,128,101,118,105,160,111,117,115,108,121,147,241,114,220,113,31,99,4,48,232,205,48,98,
129,115,128,111,114,33,235,189,113,46,38,106,46,35,106,46,32,111,3,11,0,171,37,33,
183,5,106,103,0,40,180,5,106,175,4,147,157,16,226,36,100,101,132,80,111,121,229,37,
35,55,113,6,84,115,116,100,141,162,34,91,0,86,65,89,85,45,69,48,49,80,53,93,
32,84,72,2,32,12,18,105,115,181,208,193,195,92,110,89,144,116,69,31,225,125,114,10,
139,3,43,43,143,67,41,132,52,96,59,254,32,69,37,65,98,59,39,14,0,52,33,210,
1,201,19,120,104,105,116,65,114,94,64,181,17,14,7,101,128,116,97,103,95,51,48,52,
18,8,8,111,102,102,106,241,95,113,117,101,6,117,80,210,19,0,100,101,108,116,97,224,
95,115,107,105,112,6,145,138,115,78,113,240,105,114,115,116,197,180,18,0,48,115,19,5,
177,77,209,91,49,54,254,208,80,240,48,50,240,223,149,63,102,23,140,52,104,31,104,16,
105,104,23,68,33,255,15,35,220,97,241,211,114,48,135,8,29,36,153,9,48,10,245,16,
227,63,20,15,101,127,96,142,250,200,10,242,119,255,21,9,253,115,105,241,77,5,24,5,
246,167,137,7,185,37,7,45,47,45,47,45,42,37,48,51,100,93,248,32,37,115,26,32,
45,112,79,5,10,8,114,4,255,169,101,22,5,219,202,116,31,1,89,192,6,47,38,150,
225,255,58,37,122,33,37,11,69,36,36,0,79,37,35,14,90,41,158,41,104,43,43,1,
116,237,251,0,109,97,111,240,191,187,64,65,88,77,6,185,69,237,80,102,34,106,223,0,
255,35,146,93,37,186,130,234,239,28,53,94,4,170,24,60,245,254,44,75,2,224,22,12,
1,216,129,167,31,167,31,213,61,184,48,52,93,35,197,193,224,97,67,32,217,48,125,184,
193,58,192,21,137,4,174,212,110,2,186,22,52,239,178,26,244,163,6,0,189,111,32,67,
16,187,21,46,24,254,115,112,111,255,40,67,21,56,5,46,31,46,22,131,25,254,115,127,
48,53,31,53,31,53,31,53,25,157,149,226,2,3,1,3,182,114,105,101,114,95,108,111,
24,99,97,108,130,72,20,2,99,108,111,252,117,100,221,162,162,0,31,80,2,196,208,47,
29,31,239,217,37,99,45,54,114,218,9,105,73,180,17,1,209,122,128,67,79,77,80,85,
84,69,68,1,107,177,179,13,176,59,127,147,101,177,224,121,42,35,64,105,102,100,101,102,
32,3,33,95,8,65,79,84,59,2,73,76,69,68,210,10,131,146,111,107,170,113,111,144,
48,66,0,249,18,226,40,105,95,16,101,19,18,0,131,80,2,242,231,186,85,12,0,187,
81,35,101,110,160,65,8,61,2,240,101,120,112,114,171,2,8,1,68,5,152,162,67,75,
15,75,10,110,100,105,102,242,19,111,94,107,164,31,218,47,218,47,218,33,76,22,96,32,
0,37,100,58,32,67,111,109,112,252,117,116,224,36,216,38,152,1,57,97,133,3,212,44,
3,101,21,72,241,95,97,110,110,111,116,220,91,48,205,112,138,0,226,1,116,227,2,54,
229,247,39,11,132,0,146,0,34,53,231,232,0,126,150,21,209,208,73,78,84,41,160,144,
10,62,15,62,4,199,98,1,63,15,63,6,66,79,79,185,144,64,15,191,64,7,23,0,
63,15,63,6,149,208,154,100,33,199,0,55,211,0,250,164,94,31,32,94,31,94,31,58,
32,66,84,123,0,32,109,105,115,133,208,99,190,104,63,69,98,28,9,1,214,242,87,55,
32,114,101,222,33,206,50,23,134,42,4,160,225,108,162,49,158,15,27,158,15,158,15,32,
116,129,105,224,97,99,105,0,116,121,32,101,120,99,101,101,14,100,173,132,130,10,232,21,
104,97,115,95,192,118,101,114,105,102,121,68,56,146,96,251,45,63,45,57,118,46,59,64,
3,48,57,149,0,227,47,255,47,59,67,3,48,59,72,3,15,2,55,62,82,15,54,63,
99,83,1,3,192,40,118,114,58,46,76,128,33,221,22,0,98,48,241,67,128,10,0,105,
10,2,138,130,7,108,63,108,63,110,31,49,50,93,32,86,249,177,2,32,70,228,131,68,
109,211,22,220,12,58,168,106,50,104,84,32,25,17,32,229,79,229,64,82,124,69,65,173,
96,14,98,80,80,133,83,51,80,102,255,193,241,43,0,126,144,233,80,157,84,23,1,229,
35,224,183,131,12,48,75,82,111,117,114,99,101,207,48,187,16,1,69,8,60,29,2,204,
83,15,0,95,208,145,32,115,104,111,108,100,191,180,87,97,0,118,101,32,72,32,40,83,
49,192,57,41,58,32,82,101,52,16,91,1,0,32,72,84,84,80,32,65,73,144,47,76,
76,77,230,160,100,112,12,160,12,116,32,8,103,110,32,115,112,101,99,126,116,196,177,113,
233,203,178,173,18,113,20,39,0,101,246,114,171,0,56,0,108,118,22,0,63,0,63,145,
31,0,48,57,93,32,71,108,111,98,127,162,0,77,1,65,4,6,54,159,17,45,19,16,
58,57,15,16,49,132,100,35,18,134,99,114,115,114,99,245,98,16,102,138,16,95,59,19,
195,113,203,19,15,3,123,198,16,49,51,112,119,111,119,111,73,63,5,48,112,255,120,111,
71,56,87,1,246,47,73,61,67,3,122,111,66,61,255,77,15,68,63,110,130,29,95,125,
31,125,31,29,91,39,32,255,103,16,70,144,132,96,129,16,130,111,130,104,153,74,69,18,
130,112,188,129,91,77,65,88,95,186,84,0,32,42,32,50,32,43,32,49,58,54,10,132,
33,96,128,120,80,194,49,117,101,253,234,130,40,223,4,58,2,224,6,13,2,242,130,208,
15,3,242,142,125,5,114,101,113,95,98,111,196,100,121,128,15,32,50,53,129,2,233,32,
244,114,98,60,64,32,135,198,51,5,121,6,16,5,1,125,193,123,92,34,102,108,111,119,
16,92,34,58,92,137,192,92,34,44,114,92,172,96,101,112,15,9,40,19,17,0,37,140,
115,125,34,16,253,130,110,97,109,67,103,119,217,4,195,100,125,1,60,233,97,238,65,113,
1,95,244,116,41,19,1,62,146,0,127,12,251,15,251,15,9,251,9,115,112,252,3,52,
48,57,54,117,197,37,32,232,162,116,129,211,208,146,121,34,98,191,112,32,35,50,97,35,
7,160,14,7,37,19,104,67,50,49,74,50,63,32,110,24,64,232,48,116,99,14,112,152,
66,249,48,189,224,115,116,40,34,48,80,79,83,84,244,0,38,1,45,62,252,117,114,197,
16,73,225,5,11,96,23,15,3,213,37,241,202,3,44,10,38,158,4,31,5,160,160,203,
6,119,148,24,17,4,149,16,38,189,2,7,0,182,2,41,249,20,96,45,49,92,19,24,
2,54,31,3,63,3,63,194,49,94,80,87,105,114,101,122,79,122,79,255,254,81,73,16,
140,115,132,4,115,15,115,15,115,14,166,16,200,82,84,84,254,240,97,100,86,49,116,15,
125,116,12,54,116,5,157,17,239,225,69,33,221,21,60,152,32,50,48,16,10,82,32,51,
48,18,241,247,154,15,154,15,154,13,53,154,0,9,67,34,102,55,98,124,37,100,192,16,
51,113,16,68,106,2,162,8,53,19,147,87,150,34,119,102,140,50,70,73,69,16,76,68,
83,93,11,2,73,68,69,4,78,84,160,34,34,97,110,115,119,40,101,114,34,109,80,74,
106,0,80,114,60,111,112,120,65,57,192,51,8,195,35,112,99,95,4,0,192,34,159,239,
159,230,103,49,95,28,226,95,128,116,111,112,95,111,98,106,199,96,197,59,39,44,141,0,
44,32,49,35,225,99,0,127,88,81,84,0,118,37,111,223,180,161,119,3,106,16,49,79,
106,143,71,31,71,31,90,81,73,110,223,64,105,238,100,209,20,79,23,202,226,40,240,80,
164,0,243,16,209,128,114,114,32,39,19,19,39,178,112,117,84,255,195,227,224,218,193,223,
193,209,247,241,160,175,135,72,90,18,248,48,93,46,169,175,93,79,244,167,225,131,211,227,
255,126,136,177,65,127,143,127,131,118,236,152,1,68,3,123,239,3,185,5,140,5,114,101,
99,111,114,100,24,95,109,101,47,241,146,5,44,32,52,105,184,16,56,48,154,0,125,236,
165,249,17,32,243,46,164,168,197,44,32,29,165,40,152,20,0,61,163,221,239,70,46,59,
176,15,2,58,32,32,60,37,52,31,127,213,179,41,31,41,31,30,197,1,1,65,255,65,
244,105,225,7,32,114,105,97,110,51,49,70,249,207,3,220,105,114,136,143,136,143,136,143,
105,136,139,100,2,253,137,136,105,126,191,135,142,66,3,135,135,173,11,198,241,126,46,150,
143,90,15,148,143,85,16,91,1,234,97,105,255,217,191,217,177,22,0,217,181,10,0,217,
191,116,31,217,191,143,217,188,110,49,184,2,210,178,32,70,65,43,17,251,76,54,219,15,
46,173,115,24,15,244,2,241,191,214,1,17,2,81,95,98,101,234,16,101,95,112,56,105,
112,101,34,47,28,79,173,13,83,73,0,77,45,67,82,65,83,72,93,96,32,83,105,109,
117,9,48,4,64,99,112,114,97,115,104,228,171,229,162,206,176,69,96,120,101,99,117,116,
179,160,111,0,115,16,32,40,82,48,200,64,82,49,54,0,44,32,83,49,48,32,70,73,
224,88,69,68,33,41,162,178,45,81,35,1,247,204,16,49,2,31,49,48,52,16,151,47,
244,3,44,1,255,146,44,230,191,230,191,240,15,240,15,230,191,230,191,107,123,7,140,1,
228,191,91,163,97,121,108,111,97,130,100,52,162,91,50,48,52,56,82,165,253,159,0,105,
97,80,75,144,156,145,0,96,39,7,249,179,247,183,35,236,6,220,18,102,183,144,110,32,
22,81,47,8,127,127,167,20,8,134,162,141,47,238,15,252,95,96,229,116,252,111,32,165,
6,227,2,117,5,164,34,153,39,158,14,143,248,92,32,234,149,1,106,115,77,99,112,251,
195,198,109,236,17,249,194,109,99,112,252,3,87,11,120,116,97,114,197,1,29,0,217,32,
56,166,91,184,49,48,50,172,0,51,164,190,120,101,190,127,63,190,119,44,0,158,64,80,
175,80,174,34,2,104,115,13,16,0,40,160,0,214,226,114,99,109,112,139,12,0,63,96,
114,240,96,112,111,114,169,0,6,34,149,0,194,16,100,105,111,34,41,203,5,67,139,163,
109,139,162,40,33,59,0,74,65,126,33,73,0,67,15,67,5,63,5,30,145,183,16,63,
113,28,160,32,58,10,89,6,198,35,52,1,99,192,111,109,109,97,110,100,32,31,32,18,
70,116,178,0,26,45,116,114,117,219,0,104,253,57,128,101,244,64,167,160,157,102,67,17,
171,170,166,175,255,171,35,45,175,77,47,77,47,45,175,45,173,54,62,43,167,207,20,191,
114,15,114,15,20,182,66,121,115,64,168,63,255,113,15,18,183,175,17,126,18,116,15,116,
15,116,15,122,160,254,80,33,49,103,166,94,173,145,134,50,143,50,140,239,65,140,54,52,
98,208,125,0,108,101,110,213,60,15,80,49,41,91,168,129,108,90,115,121,110,99,29,108,
80,83,162,144,167,128,3,96,45,65,47,16,66,47,69,58,204,145,108,32,64,32,100,101,
108,116,97,44,129,97,98,34,108,210,48,101,114,45,193,160,105,100,0,101,109,112,111,116,
101,110,99,48,121,32,107,101,117,160,177,21,45,98,223,100,80,62,17,61,208,241,112,161,
128,107,178,83,154,95,255,154,84,126,1,154,92,150,50,170,113,36,179,229,229,98,240,255,
50,128,16,95,16,95,19,64,15,82,96,6,246,34,35,5,251,17,81,93,2,44,205,36,
12,2,136,255,4,159,140,233,255,132,254,128,249,127,251,230,218,119,248,94,241,83,249,169,
15,255,157,146,157,2,253,212,89,255,88,250,84,255,199,15,199,8,129,4,82,83,111,117,
114,99,101,91,83,246,116,12,241,93,84,115,23,2,96,88,158,6,63,68,135,32,3,153,
4,177,90,105,102,40,33,74,1,60,41,123,135,15,135,3,236,39,78,20,100,112,160,97,
116,104,91,53,221,128,61,115,80,100,44,113,14,6,44,108,10,6,38,211,108,128,102,100,
61,45,49,44,112,129,145,24,110,103,61,246,112,110,0,99,97,99,128,104,101,95,100,105,
114,41,125,0,241,36,0,113,110,61,126,22,75,2,235,21,12,2,132,41,44,123,16,47,
111,102,102,178,33,2,95,170,34,46,108,111,103,34,44,251,70,7,199,19,108,70,8,135,
2,70,5,12,2,70,15,25,70,1,99,107,71,12,116,0,110,60,48,132,124,124,177,21,
113,110,62,61,141,10,104,124,124,108,32,10,108,32,7,103,3,124,60,124,33,134,50,235,
32,66,144,236,32,116,104,174,40,48,18,142,5,12,2,41,118,7,44,125,17,240,45,62,
117,114,4,208,131,31,131,31,190,99,192,108,107,95,100,108,61,208,99,101,17,191,209,2,
227,193,23,0,223,52,5,20,128,69,38,50,2,243,228,3,49,0,60,48,109,15,109,5,
12,92,11,85,128,37,48,51,100,93,32,79,67,19,195,53,72,26,82,117,114,101,32,55,
64,124,5,3,67,129,112,2,63,49,54,58,49,53,191,193,6,19,8,202,0,24,37,189,
3,13,4,95,10,16,191,8,36,26,23,182,2,32,4,186,1,179,208,115,225,0,112,102,
100,41,59,197,15,51,31,177,147,114,236,101,118,121,242,11,73,43,9,68,6,48,94,4,
135,205,113,68,59,208,19,111,110,108,121,27,1,216,99,97,115,227,80,242,48,98,59,160,
219,20,191,104,131,96,6,235,21,16,6,232,48,57,0,33,36,132,31,39,7,27,3,70,
80,206,7,61,36,107,105,112,134,112,1,98,249,48,116,105,110,117,183,128,255,206,97,194,
192,191,243,92,33,104,40,86,36,24,31,24,31,203,24,26,94,98,83,48,105,101,114,4,
242,55,97,5,120,0,116,13,80,105,110,99,108,117,51,25,18,57,0,114,105,238,176,14,
161,32,116,26,104,4,36,46,52,97,97,18,111,112,95,0,104,101,120,91,54,53,93,44,
35,10,0,109,96,91,51,51,10,64,117,110,176,115,105,103,110,79,193,196,146,110,142,0,
38,112,26,0,37,64,10,70,14,208,32,42,10,114,3,32,102,122,0,110,40,34,47,32,
100,101,118,47,117,65,144,100,111,192,109,34,44,34,114,98,111,112,241,34,97,54,4,95,
111,107,61,46,0,78,17,102,101,133,17,40,23,4,44,49,116,21,16,4,41,242,44,38,
0,41,61,157,53,21,5,234,18,64,5,195,44,19,39,1,33,61,48,41,97,8,41,164,
211,111,17,21,7,41,123,58,51,62,43,0,102,31,227,102,31,102,24,115,104,97,103,32,
28,17,175,6,67,173,13,59,19,41,59,109,101,29,160,121,6,40,63,19,21,4,44,51,
50,41,59,195,81,21,118,80,39,92,48,39,47,181,208,34,5,114,87,115,207,241,100,101,
61,48,44,120,104,114,99,124,80,60,19,117,146,213,3,44,255,244,146,225,9,247,40,101,
223,101,217,255,15,255,15,69,79,127,69,76,118,223,205,159,121,49,105,146,117,214,167,34,
87,220,114,105,4,144,119,33,166,47,32,255,227,29,2,8,102,105,114,44,112,101,120,116,
101,68,114,110,101,0,97,116,116,2,144,116,139,166,34,1,96,95,36,17,97,114,116,28,
17,247,12,84,209,0,253,2,97,115,48,78,113,231,129,198,147,63,136,68,141,20,143,70,
184,50,179,140,37,71,44,38,127,96,2,216,60,39,31,39,31,39,25,121,161,175,215,100,
245,19,48,98,128,64,119,3,18,200,100,127,51,41,25,79,109,32,39,65,103,163,19,20,
95,115,212,0,61,141,110,3,46,247,113,219,0,113,95,98,73,176,106,115,0,42,41,49,
33,110,86,16,248,16,116,11,161,192,42,5,117,177,0,40,34,80,79,8,83,84,34,1,
24,78,85,76,76,255,4,8,16,18,38,20,23,31,23,21,139,101,165,36,58,3,220,48,
44,196,34,17,53,12,2,41,43,0,176,194,243,175,200,59,195,124,124,17,3,111,176,217,
33,247,0,114,97,9,16,100,61,198,23,233,15,233,0,62,15,11,24,246,29,67,5,12,
3,111,108,108,98,254,97,71,112,5,47,213,21,212,31,252,63,252,56,53,63,183,56,0,
192,255,57,4,10,15,47,125,120,66,44,63,15,167,1,158,160,112,112,31,18,63,49,48,
58,136,49,54,44,211,5,63,34,59,45,56,3,233,6,227,177,114,101,112,108,97,121,248,
34,58,34,62,39,65,8,111,101,29,72,31,33,67,50,19,191,20,62,61,50,48,15,9,
60,252,51,48,155,112,93,29,80,31,80,31,80,31,37,63,3,21,31,37,52,65,99,107,
110,111,119,29,40,48,103,217,0,101,1,156,132,99,108,101,112,97,110,117,112,186,217,151,
28,202,163,48,0,93,41,40,118,111,105,100,41,7,218,113,96,50,219,114,95,97,116,111,
109,11,194,208,226,115,119,171,64,95,109,115,40,192,41,43,56,54,52,48,0,1,245,36,
191,184,209,2,229,91,159,199,15,199,15,199,5,83,186,1,1,172,3,32,40,72,84,84,
80,32,16,37,100,41,32,10,112,32,110,111,232,32,45,45,50,162,32,50,160,189,18,2,
77,255,76,16,131,18,227,11,241,170,80,228,143,47,143,33,195,8,223,179,208,7,111,7,
104,180,207,180,206,57,125,245,73,13,247,140,50,21,247,18,246,98,254,160,87,15,160,255,
160,255,224,48,93,32,87,105,249,80,71,111,106,208,254,109,75,103,181,246,210,224,69,176,
172,255,172,255,153,5,65,53,17,125,10,100,111,117,38,145,101,80,108,97,112,115,95,0,
61,149,16,119,97,17,34,32,45,32,116,219,193,117,84,116,252,111,116,7,224,126,65,35,
0,140,79,255,0,128,224,25,23,11,115,112,143,86,68,4,99,111,109,73,118,32,95,119,
217,1,61,32,178,214,32,218,63,94,9,58,70,5,232,0,95,50,16,68,8,235,38,4,
251,100,115,137,7,117,187,0,207,18,252,82,242,32,52,225,45,62,141,5,255,32,113,20,
8,36,113,29,13,109,97,120,147,3,103,87,217,20,100,253,23,3,62,59,179,27,4,46,
5,152,3,84,1,224,31,255,224,31,224,31,224,31,207,52,212,24,217,34,177,15,130,1,
24,114,116,116,176,1,185,21,62,32,40,253,203,19,41,171,13,40,0,209,16,167,15,167,
15,167,15,128,49,54,93,32,82,84,84,2,214,143,168,15,168,2,88,82,145,196,101,109,
105,155,240,132,116,114,144,201,32,42,32,50,31,32,199,77,0,159,24,40,2,118,97,114,
170,64,1,32,26,33,112,16,105,4,192,129,224,115,116,101,34,112,100,224,121,108,111,144,
192,106,115,4,111,110,47,1,44,38,101,110,118,123,133,115,56,5,44,106,5,119,166,15,
4,117,48,58,244,32,33,80,64,109,109,32,89,192,135,208,70,2,63,153,114,52,15,52,
5,34,31,34,31,34,31,48,52,8,93,32,69,67,0,32,74,83,79,12,78,32,197,5,
154,99,111,118,101,114,208,102,108,111,119,45,26,52,44,17,249,144,0,82,49,52,32,70,
73,88,58,32,32,83,101,112,97,203,96,101,32,0,67,79,77,80,76,69,84,69,0,68,
32,40,34,79,75,34,44,18,32,155,96,48,41,153,195,80,69,78,192,68,73,78,71,32,
40,245,67,42,85,33,35,2,50,50,41,33,175,194,111,110,99,35,160,133,18,42,102,105,
38,160,71,210,117,29,40,49,40,52,91,46,32,88,0,63,32,34,61,86,4,34,48,16,
114,1,102,51,59,3,114,99,115,55,15,55,5,50,50,48,0,158,32,198,2,51,5,198,
4,116,213,80,97,114,100,115,45,49,231,49,108,105,97,73,0,19,17,45,101,24,115,99,
97,247,208,255,0,99,101,105,124,112,116,170,3,231,178,16,3,95,213,110,0,34,240,110,
111,110,101,133,1,36,32,29,5,4,226,7,154,16,239,227,22,35,91,51,48,55,50,12,
93,44,14,5,39,64,99,91,54,49,76,52,52,95,33,118,0,112,108,75,0,115,118,110,
178,20,36,4,44,58,80,193,227,15,3,41,131,196,16,156,17,61,37,115,124,109,94,193,
63,7,0,9,160,6,1,19,33,7,1,151,225,114,61,8,37,100,124,239,49,61,37,108,
108,140,100,124,81,19,28,0,34,44,10,141,34,216,110,97,109,133,16,204,73,34,12,1,
81,18,135,194,64,197,16,58,163,111,117,114,99,219,32,125,52,210,44,37,54,68,4,104,
2,49,17,238,96,117,178,110,67,97,108,111,159,128,4,1,41,53,88,78,44,154,20,132,
3,64,162,32,40,236,0,60,0,61,32,48,32,124,124,32,40,119,225,1,222,80,18,0,
62,0,16,238,11,32,1,33,255,7,49,45,17,144,16,126,1,4,144,30,23,76,24,43,
29,191,19,1,32,63,32,63,32,63,67,64,32,48,82,203,19,91,30,63,30,63,49,31,
50,92,232,40,214,35,117,229,93,0,56,68,96,42,41,176,6,238,7,6,48,247,75,39,
23,16,130,244,102,6,32,131,243,76,41,155,0,230,119,130,241,108,180,111,107,37,0,42,
0,76,80,18,40,196,5,114,102,36,0,123,92,34,1,106,4,92,34,58,37,115,44,92,
78,34,69,5,157,3,21,0,92,34,165,160,34,62,125,170,129,62,27,142,9,52,51,94,
2,102,108,136,117,115,104,93,0,41,32,61,178,16,239,192,20,123,3,184,245,27,0,33,
27,1,152,4,211,230,255,118,128,17,0,79,143,130,31,130,31,130,25,108,211,145,147,124,
58,32,100,179,174,6,107,50,138,25,85,128,125,254,10,86,4,16,17,174,18,247,5,17,
16,56,49,15,9,15,153,35,17,9,233,33,63,21,116,105,109,101,3,139,96,14,1,46,
51,102,44,34,10,88,34,92,34,205,117,20,1,100,35,0,99,120,111,97,108,66,16,98,
96,16,5,34,161,95,4,104,105,34,8,104,101,99,107,112,6,111,148,0,22,10,112,105,
112,101,115,97,236,176,101,99,117,116,62,5,98,2,116,192,105,101,114,95,108,111,32,128,
47,10,203,22,2,117,16,117,179,18,97,108,148,34,29,6,255,226,119,17,1,250,48,75,
3,244,139,26,5,23,6,244,133,241,24,7,105,112,99,18,13,217,138,93,10,202,192,224,
103,95,51,48,52,167,10,130,91,21,5,113,130,227,115,107,105,223,240,20,6,71,70,115,
253,202,16,115,23,128,24,5,185,47,185,39,199,79,199,79,111,199,65,123,73,193,72,130,
133,44,158,156,85,33,112,44,45,62,207,22,218,68,10,207,23,44,32,255,198,16,195,19,
62,48,189,26,76,0,180,27,16,4,174,30,252,44,10,42,95,42,83,23,8,176,175,120,
16,33,15,63,186,174,92,10,34,4,207,22,63,15,179,172,44,10,237,206,26,44,179,117,
200,20,44,85,144,194,24,39,100,127,9,110,216,75,251,63,97,244,178,52,186,117,67,81
};
static const size_t VAYU_RUNTIME_COMP_LEN = 34296U;
static const size_t VAYU_RUNTIME_ORIG_LEN = 91312U;
static char *vayu_decompress_runtime(size_t *out_len) {
    char *out = (char *)malloc(VAYU_RUNTIME_ORIG_LEN + 1);
    if (!out) return NULL;
    size_t ip = 0, op = 0;
    while (ip < VAYU_RUNTIME_COMP_LEN) {
        unsigned char flags = VAYU_RUNTIME_COMP[ip++];
        for (int b = 0; b < 8 && ip < VAYU_RUNTIME_COMP_LEN; b++) {
            if (flags & (1U << b)) {
                if (ip + 1 >= VAYU_RUNTIME_COMP_LEN) { free(out); return NULL; }
                unsigned int lo = VAYU_RUNTIME_COMP[ip++];
                unsigned int hi = VAYU_RUNTIME_COMP[ip++];
                size_t dist = (((hi & 0xF0U) << 4) | lo) + 1U;
                size_t len = (hi & 0x0FU) + 3U;
                if (dist > op || op + len > VAYU_RUNTIME_ORIG_LEN) { free(out); return NULL; }
                for (size_t k = 0; k < len; k++) out[op + k] = out[op - dist + k];
                op += len;
            } else {
                if (op >= VAYU_RUNTIME_ORIG_LEN) { free(out); return NULL; }
                out[op++] = (char)VAYU_RUNTIME_COMP[ip++];
            }
        }
    }
    if (op != VAYU_RUNTIME_ORIG_LEN) { free(out); return NULL; }
    out[op] = '\0';
    if (out_len) *out_len = op;
    return out;
}



static void emit_c_str(FILE *f, const char *s) {
    fputc('"', f);
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        if (*p == '"' || *p == '\\') { fputc('\\', f); fputc((int)*p, f); }
        else if (*p == '\n') fputs("\\n", f);
        else if (*p == '\r') fputs("\\r", f);
        else if (*p == '\t') fputs("\\t", f);
        else if (*p < 0x20 || *p >= 0x7f) fprintf(f, "\\%03o", (unsigned int)*p);
        else fputc((int)*p, f);
    }
    fputc('"', f);
}

typedef struct {
    const char *p;
    FILE *out;
    int tmp_id;
    bool ok;
} CodegenCtx;

static void cg_ws(CodegenCtx *cg) { while (*cg->p && isspace((unsigned char)*cg->p)) cg->p++; }
static int cg_or(CodegenCtx *cg);

static int cg_primary(CodegenCtx *cg) {
    cg_ws(cg);
    if (!cg->ok) return -1;
    if (*cg->p == '(') {
        cg->p++;
        int id = cg_or(cg);
        cg_ws(cg);
        if (*cg->p != ')') { cg->ok = false; return -1; }
        cg->p++;
        return id;
    }
    if (*cg->p == '-') {
        cg->p++; cg_ws(cg);
        if (strncmp(cg->p, "9223372036854775808", 19) == 0 && !isdigit((unsigned char)cg->p[19])) {
            cg->p += 19;
            int id = cg->tmp_id++;
            fprintf(cg->out, "  Value t%d = { .kind = VAL_INT, .i_val = INT64_MIN, .b_val = false, .s_val = {0} };\n", id);
            return id;
        }
        int sub = cg_primary(cg);
        if (!cg->ok) return -1;
        int id = cg->tmp_id++;
        fprintf(cg->out, "  Value t%d = { .kind = VAL_INT, .i_val = 0, .b_val = false, .s_val = {0} };\n", id);
        fprintf(cg->out, "  if (t%d.kind != VAL_INT || !chk_neg(t%d.i_val, &t%d.i_val)) { snprintf(err_buf, err_sz, \"Unary '-' error\"); return false; }\n", sub, sub, id);
        return id;
    }
    if (*cg->p == '!') {
        cg->p++;
        int sub = cg_primary(cg);
        if (!cg->ok) return -1;
        int id = cg->tmp_id++;
        fprintf(cg->out, "  if (t%d.kind == VAL_STR) { snprintf(err_buf, err_sz, \"Logical '!' invalid on str\"); return false; }\n", sub);
        fprintf(cg->out, "  Value t%d = { .kind = VAL_BOOL, .i_val = 0, .b_val = (t%d.kind == VAL_BOOL ? !t%d.b_val : !t%d.i_val), .s_val = {0} };\n", id, sub, sub, sub);
        return id;
    }
    if (*cg->p == '"') {
        cg->p++;
        char sbuf[MAX_VAL_STR] = {0}; size_t k = 0;
        while (*cg->p && *cg->p != '"') {
            char ch = *cg->p++;
            if (ch == '\\') {
                char esc = *cg->p++;
                if (esc == 'n') ch = '\n'; else if (esc == 't') ch = '\t'; else if (esc == 'r') ch = '\r'; else ch = esc;
            }
            if (k + 1 >= sizeof(sbuf)) { cg->ok = false; return -1; }
            sbuf[k++] = ch;
        }
        if (*cg->p != '"') { cg->ok = false; return -1; }
        cg->p++; sbuf[k] = '\0';
        int id = cg->tmp_id++;
        fprintf(cg->out, "  Value t%d = { .kind = VAL_STR, .i_val = 0, .b_val = false, .s_val = {0} }; snprintf(t%d.s_val, sizeof(t%d.s_val), \"%%s\", ", id, id, id);
        emit_c_str(cg->out, sbuf);
        fprintf(cg->out, ");\n");
        return id;
    }
    if (isdigit((unsigned char)*cg->p)) {
        char *end = NULL;
        long long n = strtoll(cg->p, &end, 10);
        cg->p = end;
        int id = cg->tmp_id++;
        fprintf(cg->out, "  Value t%d = { .kind = VAL_INT, .i_val = %lldLL, .b_val = false, .s_val = {0} };\n", id, n);
        return id;
    }
    if (isalpha((unsigned char)*cg->p) || *cg->p == '_') {
        char name[128] = {0}; int k = 0;
        while ((isalnum((unsigned char)*cg->p) || *cg->p == '_' || *cg->p == '.') && k + 1 < (int)sizeof(name)) name[k++] = *cg->p++;
        int id = cg->tmp_id++;
        if (strcmp(name, "true") == 0) {
            fprintf(cg->out, "  Value t%d = { .kind = VAL_BOOL, .i_val = 1, .b_val = true, .s_val = {0} };\n", id);
            return id;
        }
        if (strcmp(name, "false") == 0) {
            fprintf(cg->out, "  Value t%d = { .kind = VAL_BOOL, .i_val = 0, .b_val = false, .s_val = {0} };\n", id);
            return id;
        }
        fprintf(cg->out, "  const Value *p%d = env_get(env, ", id);
        emit_c_str(cg->out, name);
        fprintf(cg->out, "); if (!p%d) { snprintf(err_buf, err_sz, \"Undefined runtime value\"); return false; } Value t%d = *p%d;\n", id, id, id);
        return id;
    }
    cg->ok = false; return -1;
}

static int cg_mul(CodegenCtx *cg) {
    int l = cg_primary(cg);
    while (cg->ok) {
        cg_ws(cg);
        char op = *cg->p;
        if (op != '*' && op != '/' && op != '%') break;
        cg->p++;
        int r = cg_primary(cg);
        if (!cg->ok) return -1;
        int id = cg->tmp_id++;
        const char *fn = (op == '*') ? "chk_mul" : (op == '/') ? "chk_div" : "chk_mod";
        fprintf(cg->out, "  Value t%d = { .kind = VAL_INT, .i_val = 0, .b_val = false, .s_val = {0} };\n", id);
        fprintf(cg->out, "  if (t%d.kind != VAL_INT || t%d.kind != VAL_INT || !%s(t%d.i_val, t%d.i_val, &t%d.i_val)) { snprintf(err_buf, err_sz, \"Arithmetic error\"); return false; }\n", l, r, fn, l, r, id);
        l = id;
    }
    return l;
}

static int cg_add(CodegenCtx *cg) {
    int l = cg_mul(cg);
    while (cg->ok) {
        cg_ws(cg);
        char op = *cg->p;
        if (op != '+' && op != '-') break;
        cg->p++;
        int r = cg_mul(cg);
        if (!cg->ok) return -1;
        int id = cg->tmp_id++;
        const char *fn = (op == '+') ? "chk_add" : "chk_sub";
        fprintf(cg->out, "  Value t%d = { .kind = VAL_INT, .i_val = 0, .b_val = false, .s_val = {0} };\n", id);
        fprintf(cg->out, "  if (t%d.kind != VAL_INT || t%d.kind != VAL_INT || !%s(t%d.i_val, t%d.i_val, &t%d.i_val)) { snprintf(err_buf, err_sz, \"Arithmetic error\"); return false; }\n", l, r, fn, l, r, id);
        l = id;
    }
    return l;
}

static int cg_cmp(CodegenCtx *cg) {
    int l = cg_add(cg);
    if (!cg->ok) return -1;
    cg_ws(cg);
    int op = 0;
    if (strncmp(cg->p, "==", 2) == 0) { op = 1; cg->p += 2; }
    else if (strncmp(cg->p, "!=", 2) == 0) { op = 2; cg->p += 2; }
    else if (strncmp(cg->p, "<=", 2) == 0) { op = 3; cg->p += 2; }
    else if (strncmp(cg->p, ">=", 2) == 0) { op = 4; cg->p += 2; }
    else if (*cg->p == '<') { op = 5; cg->p += 1; }
    else if (*cg->p == '>') { op = 6; cg->p += 1; }
    else return l;
    int r = cg_add(cg);
    if (!cg->ok) return -1;
    int id = cg->tmp_id++;
    fprintf(cg->out, "  Value t%d = { .kind = VAL_BOOL, .i_val = 0, .b_val = false, .s_val = {0} };\n", id);
    fprintf(cg->out, "  if (t%d.kind != t%d.kind) { snprintf(err_buf, err_sz, \"Type mismatch\"); return false; }\n", l, r);
    if (op == 1) fprintf(cg->out, "  t%d.b_val = (t%d.kind == VAL_INT ? t%d.i_val == t%d.i_val : t%d.kind == VAL_BOOL ? t%d.b_val == t%d.b_val : strcmp(t%d.s_val, t%d.s_val) == 0);\n", id, l, l, r, l, l, r, l, r);
    else if (op == 2) fprintf(cg->out, "  t%d.b_val = (t%d.kind == VAL_INT ? t%d.i_val != t%d.i_val : t%d.kind == VAL_BOOL ? t%d.b_val != t%d.b_val : strcmp(t%d.s_val, t%d.s_val) != 0);\n", id, l, l, r, l, l, r, l, r);
    else {
        const char *sym = (op == 3) ? "<=" : (op == 4) ? ">=" : (op == 5) ? "<" : ">";
        fprintf(cg->out, "  if (t%d.kind != VAL_INT) { snprintf(err_buf, err_sz, \"Ordering requires int\"); return false; }\n", l);
        fprintf(cg->out, "  t%d.b_val = (t%d.i_val %s t%d.i_val);\n", id, l, sym, r);
    }
    fprintf(cg->out, "  t%d.i_val = t%d.b_val ? 1 : 0;\n", id, id);
    return id;
}

static int cg_and(CodegenCtx *cg) {
    int l = cg_cmp(cg);
    while (cg->ok) {
        cg_ws(cg);
        if (strncmp(cg->p, "&&", 2) != 0) break;
        cg->p += 2;
        int id = cg->tmp_id++;
        fprintf(cg->out, "  if (t%d.kind == VAL_STR) { snprintf(err_buf, err_sz, \"Logical '&&' invalid on str\"); return false; }\n", l);
        fprintf(cg->out, "  Value t%d = { .kind = VAL_BOOL, .i_val = 0, .b_val = false, .s_val = {0} };\n", id);
        fprintf(cg->out, "  if (t%d.kind == VAL_BOOL ? t%d.b_val : t%d.i_val != 0) {\n", l, l, l);
        int r = cg_cmp(cg);
        if (!cg->ok) return -1;
        fprintf(cg->out, "  if (t%d.kind == VAL_STR) { snprintf(err_buf, err_sz, \"Logical '&&' invalid on str\"); return false; }\n", r);
        fprintf(cg->out, "  t%d.b_val = (t%d.kind == VAL_BOOL ? t%d.b_val : t%d.i_val != 0); t%d.i_val = t%d.b_val ? 1 : 0;\n  }\n", id, r, r, r, id, id);
        l = id;
    }
    return l;
}

static int cg_or(CodegenCtx *cg) {
    int l = cg_and(cg);
    while (cg->ok) {
        cg_ws(cg);
        if (strncmp(cg->p, "||", 2) != 0) break;
        cg->p += 2;
        int id = cg->tmp_id++;
        fprintf(cg->out, "  if (t%d.kind == VAL_STR) { snprintf(err_buf, err_sz, \"Logical '||' invalid on str\"); return false; }\n", l);
        fprintf(cg->out, "  Value t%d = { .kind = VAL_BOOL, .i_val = 1, .b_val = true, .s_val = {0} };\n", id);
        fprintf(cg->out, "  if (!(t%d.kind == VAL_BOOL ? t%d.b_val : t%d.i_val != 0)) {\n", l, l, l);
        int r = cg_and(cg);
        if (!cg->ok) return -1;
        fprintf(cg->out, "  if (t%d.kind == VAL_STR) { snprintf(err_buf, err_sz, \"Logical '||' invalid on str\"); return false; }\n", r);
        fprintf(cg->out, "  t%d.b_val = (t%d.kind == VAL_BOOL ? t%d.b_val : t%d.i_val != 0); t%d.i_val = t%d.b_val ? 1 : 0;\n  }\n", id, r, r, r, id, id);
        l = id;
    }
    return l;
}

static bool emit_compiled_expr_fn(FILE *f, const char *fn_name, const char *expr) {
    fprintf(f, "static bool %s(const ValEnv *env, Value *out, char *err_buf, size_t err_sz) {\n  (void)env; (void)err_buf; (void)err_sz;\n", fn_name);
    CodegenCtx cg = { .p = expr, .out = f, .tmp_id = 0, .ok = true };
    int res = cg_or(&cg);
    if (!cg.ok || res < 0) return false;
    fprintf(f, "  *out = t%d; return true;\n}\n", res);
    return true;
}

static void emit_compiled_ast_struct(FILE *f, const FlowAST *ast, const StaticReport *rep) {
    fprintf(f, "static const FlowAST VAYU_COMPILED_AST = {\n  .name = "); emit_c_str(f, ast->name);
    fprintf(f, ", .source_sha256 = "); emit_c_str(f, ast->source_sha256);
    fprintf(f, ",\n  .allow_count = %d, .allows = {", ast->allow_count);
    if (ast->allow_count == 0) fputs("{{0}}", f);
    for (int i = 0; i < ast->allow_count; i++) {
        fprintf(f, "{"); emit_c_str(f, ast->allows[i].kind); fputc(',', f); emit_c_str(f, ast->allows[i].target); fprintf(f, "},");
    }
    fprintf(f, "},\n  .budget = { %s, %s, %s, %s, %lldLL, %d, %lldLL },\n",
            ast->budget.has_budget ? "true" : "false", ast->budget.has_max_wire ? "true" : "false",
            ast->budget.has_max_calls ? "true" : "false", ast->budget.has_max_rtt ? "true" : "false",
            (long long)ast->budget.max_wire_bytes, ast->budget.max_calls, (long long)ast->budget.max_rtt_ms);
    fprintf(f, "  .source_count = %d, .sources = {", ast->source_count);
    if (ast->source_count == 0) fputs("{{0}}", f);
    for (int i = 0; i < ast->source_count; i++) {
        fprintf(f, "{"); emit_c_str(f, ast->sources[i].name); fputc(',', f); emit_c_str(f, ast->sources[i].url);
        fputc(',', f); emit_c_str(f, ast->sources[i].host); fprintf(f, "},");
    }
    fprintf(f, "},\n  .mcp_count = %d, .mcps = {", ast->mcp_count);
    if (ast->mcp_count == 0) fputs("{{0}}", f);
    for (int i = 0; i < ast->mcp_count; i++) {
        fprintf(f, "{"); emit_c_str(f, ast->mcps[i].name); fputc(',', f); emit_c_str(f, ast->mcps[i].transport);
        fputc(',', f); emit_c_str(f, ast->mcps[i].command); fprintf(f, ", %d},", ast->mcps[i].line);
    }
    fprintf(f, "},\n  .step_count = %d, .steps = {\n", ast->step_count);
    if (ast->step_count == 0) fputs("    { (StepKind)0 }", f);
    for (int i = 0; i < ast->step_count; i++) {
        const StepDecl *s = &ast->steps[i];
        fprintf(f, "    { (StepKind)%d, ", (int)s->kind); emit_c_str(f, s->var); fputs(", ", f); emit_c_str(f, s->type_annot);
        fprintf(f, ", %d, ", s->line); emit_c_str(f, s->source); fputs(", ", f); emit_c_str(f, s->tool); fputs(", ", f); emit_c_str(f, s->params);
        fputs(", {", f);
        if (s->field_count == 0) fputs("{0}", f);
        for (int k = 0; k < s->field_count; k++) { emit_c_str(f, s->fields[k]); fputc(',', f); }
        fprintf(f, "}, {0}, %d, %lldLL, %d, %d, \"\", \"\", %s, %d, %d },\n",
                s->field_count, (long long)s->cache_ttl_ms, s->retry_count, s->coalesced_with,
                s->has_verify ? "true" : "false", s->tier_conf_threshold, s->reason_local_conf);
    }
    fprintf(f, "  },\n  .invariant_count = %d, .invariants = {", ast->invariant_count);
    if (ast->invariant_count == 0) fputs("{{0}}", f);
    for (int i = 0; i < ast->invariant_count; i++) {
        fprintf(f, "{"); emit_c_str(f, ast->invariants[i].name); fprintf(f, ", \"\", %d},", ast->invariants[i].line);
    }
    fprintf(f, "},\n  .sync_count = %d, .syncs = {", ast->sync_count);
    if (ast->sync_count == 0) fputs("{{0}}", f);
    for (int i = 0; i < ast->sync_count; i++) {
        fprintf(f, "{"); emit_c_str(f, ast->syncs[i].payload_var); fputc(',', f); emit_c_str(f, ast->syncs[i].target_source);
        fprintf(f, ", %s, %d},", ast->syncs[i].delta_only ? "true" : "false", ast->syncs[i].line);
    }
    fprintf(f, "},\n  .pipe_count = %d, .pipes = {", ast->pipe_count);
    if (ast->pipe_count == 0) fputs("{{0}}", f);
    for (int i = 0; i < ast->pipe_count; i++) {
        fprintf(f, "{"); emit_c_str(f, ast->pipes[i].from_var); fputc(',', f); emit_c_str(f, ast->pipes[i].target_mcp);
        fputc(',', f); emit_c_str(f, ast->pipes[i].target_tool); fprintf(f, ", %d},", ast->pipes[i].line);
    }
    fprintf(f, "},\n  .emit_var = "); emit_c_str(f, ast->emit_var);
    fprintf(f, ", .has_emit = %s\n};\n", ast->has_emit ? "true" : "false");
    fprintf(f, "static const StaticReport VAYU_COMPILED_REP = { %d, %d, %d, %d, %d, %d, %lldLL };\n",
            rep->unique_fetch_calls, rep->unique_mcp_calls, rep->coalesced_count, rep->total_projected_fields,
            rep->sync_calls, rep->pipe_calls, (long long)rep->estimated_wire_bytes);
}

static int invoke_gcc_aot(const char *out_bin, const char *c_file) {
    const char *cc = getenv("CC");
    if (!cc || !*cc) cc = "gcc";
    pid_t pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) {
        char *argv[] = { (char *)cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                         "-Wstrict-prototypes", "-pthread", "-DVAYU_AOT_COMPILED", "-o", (char *)out_bin, (char *)c_file, NULL };
        execvp(cc, argv);
        _exit(127);
    }
    int status = 0; waitpid(pid, &status, 0);
    return (WIFEXITED(status) && WEXITSTATUS(status) == 0) ? 0 : -1;
}

static bool same_file_path(const char *a,const char *b) {
    struct stat sa,sb;return a&&b&&(!strcmp(a,b)||(stat(a,&sa)==0&&stat(b,&sb)==0&&sa.st_dev==sb.st_dev&&sa.st_ino==sb.st_ino));
}
static int aot_build_binary(const FlowAST *ast, const StaticReport *rep, const char *out_bin, const char *emit_c_path) {
    char c_tmp[560];
    int pn=emit_c_path?snprintf(c_tmp,sizeof(c_tmp),"%s",emit_c_path):snprintf(c_tmp,sizeof(c_tmp),"%s.aot.%d.c",out_bin,(int)getpid());
    if(pn<0 || (size_t)pn>=sizeof(c_tmp) || same_file_path(c_tmp,out_bin))return 1;
    FILE *f = fopen(c_tmp, "wb");
    if (!f) { fprintf(stderr, "[VAYU-E001] Cannot create temporary AOT C file: %s\n", c_tmp); return 1; }

    /* R18 FIX: Self-contained embedded C11 runtime — ZERO external vayu_compiler.c dependency! */
    fputs("#define VAYU_AOT_COMPILED 1\n", f);
    size_t rt_len = 0;
    char *rt_src = vayu_decompress_runtime(&rt_len);
    bool rt_ok = rt_src && (fwrite(rt_src, 1, rt_len, f) == rt_len);
    free(rt_src);
    if (!rt_ok) { fclose(f); if (!emit_c_path) remove(c_tmp); return 1; }
    fputs("\n/* === TRUE NATIVE COMPILED AST & TYPED EXPRESSION FUNCTIONS (R19) === */\n", f);
    emit_compiled_ast_struct(f, ast, rep);

    for (int i = 0; i < ast->step_count; i++) {
        if (ast->steps[i].kind == STEP_COMPUTE || (ast->steps[i].kind == STEP_REASON && ast->steps[i].source[0])) {
            char fn[64]; snprintf(fn, sizeof(fn), "aot_step_fn_%d", i);
            if (!emit_compiled_expr_fn(f, fn, ast->steps[i].expr)) { fclose(f); if (!emit_c_path) remove(c_tmp); return 4; }
            if (ast->steps[i].kind == STEP_COMPUTE && ast->steps[i].has_verify) {
                snprintf(fn, sizeof(fn), "aot_verify_fn_%d", i);
                if (!emit_compiled_expr_fn(f, fn, ast->steps[i].verify_expr)) { fclose(f); if (!emit_c_path) remove(c_tmp); return 4; }
            }
        }
    }
    for (int i = 0; i < ast->invariant_count; i++) {
        char fn[64]; snprintf(fn, sizeof(fn), "aot_invar_fn_%d", i);
        if (!emit_compiled_expr_fn(f, fn, ast->invariants[i].expr)) { fclose(f); if (!emit_c_path) remove(c_tmp); return 4; }
    }

    fputs("static bool aot_eval_step(int idx, const ValEnv *env, Value *out, char *err_buf, size_t err_sz) {\n  (void)env; (void)out; (void)err_buf; (void)err_sz;\n  switch (idx) {\n", f);
    for (int i = 0; i < ast->step_count; i++)
        if (ast->steps[i].kind == STEP_COMPUTE || (ast->steps[i].kind == STEP_REASON && ast->steps[i].source[0])) fprintf(f, "    case %d: return aot_step_fn_%d(env, out, err_buf, err_sz);\n", i, i);
    fputs("    default: return false;\n  }\n}\n", f);

    fputs("static bool aot_eval_verify(int idx, const ValEnv *env, Value *out, char *err_buf, size_t err_sz) {\n  (void)env; (void)out; (void)err_buf; (void)err_sz;\n  switch (idx) {\n", f);
    for (int i = 0; i < ast->step_count; i++)
        if (ast->steps[i].kind == STEP_COMPUTE && ast->steps[i].has_verify) fprintf(f, "    case %d: return aot_verify_fn_%d(env, out, err_buf, err_sz);\n", i, i);
    fputs("    default: return false;\n  }\n}\n", f);

    fputs("static bool aot_eval_invar(int idx, const ValEnv *env, Value *out, char *err_buf, size_t err_sz) {\n  (void)env; (void)out; (void)err_buf; (void)err_sz;\n  switch (idx) {\n", f);
    for (int i = 0; i < ast->invariant_count; i++)
        fprintf(f, "    case %d: return aot_invar_fn_%d(env, out, err_buf, err_sz);\n", i, i);
    fputs("    default: return false;\n  }\n}\n", f);

    fputs(
        "int main(int argc, char **argv) {\n"
        "  signal(SIGPIPE, SIG_IGN);\n"
        "  const char *cache_dir = NULL, *ckpt_dir = NULL, *receipt_path = NULL;\n"
        "  bool live_http = false;\n"
        "  for (int i = 1; i < argc; i++) {\n"
        "    if (strcmp(argv[i], \"--cache\") == 0) { if (i + 1 >= argc) return 1; cache_dir = argv[++i]; }\n"
        "    else if (strcmp(argv[i], \"--checkpoint\") == 0) { if (i + 1 >= argc) return 1; ckpt_dir = argv[++i]; }\n"
        "    else if (strcmp(argv[i], \"--receipt\") == 0) { if (i + 1 >= argc) return 1; receipt_path = argv[++i]; }\n"
        "    else if (strcmp(argv[i], \"--live-http\") == 0) live_http = true;\n"
        "    else { fprintf(stderr, \"[VAYU-E001] Unknown CLI flag '%s'\\n\", argv[i]); return 1; }\n"
        "  }\n"
        "  return run_native_flow(&VAYU_COMPILED_AST, &VAYU_COMPILED_REP, cache_dir, ckpt_dir, receipt_path, false, live_http);\n"
        "}\n", f);

    if (fclose(f) != 0) { if (!emit_c_path) remove(c_tmp); return 1; }
    int rc = invoke_gcc_aot(out_bin, c_tmp);
    if (!emit_c_path) remove(c_tmp);
    if (rc != 0) { fprintf(stderr, "AOT native compilation failed\n"); return 1; }
    printf("AOT_BUILD_OK: compiled native AST binary -> %s\n", out_bin);
    return 0;
}

/* Emit the shared JSON parsing subset from the self-contained runtime source. */
static bool emit_edge_json_helpers(FILE *f) {
    size_t rt_len = 0;
    char *rt = vayu_decompress_runtime(&rt_len);
    if (!rt) return false;
    const char *a = strstr(rt, "static size_t utf8_width(");
    const char *b = a ? strstr(a, "/* R12 FIX:") : NULL;
    const char *c = strstr(rt, "typedef struct {\nconst char *p;\nbool ok;\nchar err[128];\n} JsonParser;");
    const char *d = c ? strstr(c, "typedef struct {\nchar key[MAX_IDENT];\nValue val;") : NULL;
    bool ok = a && b && c && d && fwrite(a,1,(size_t)(b-a),f)==(size_t)(b-a) && fwrite(c,1,(size_t)(d-c),f)==(size_t)(d-c);
    free(rt);
    return ok;
}
/* R17 FIX: Complete strict recursive-descent JSON validator inside generated Edge Filter! */
static int dual_target_split_build(const FlowAST *ast, const StaticReport *rep, const char *out_dir) {
    mkdir(out_dir, 0755);
    char local_bin[512], edge_c[512], edge_bin[512];
    snprintf(local_bin, sizeof(local_bin), "%s/%s_local", out_dir, ast->name);
    snprintf(edge_c, sizeof(edge_c), "%s/%s_edge_filter.c", out_dir, ast->name);
    snprintf(edge_bin, sizeof(edge_bin), "%s/%s_edge_filter", out_dir, ast->name);

    if (aot_build_binary(ast, rep, local_bin, NULL) != 0) return 1;

    FILE *ef = fopen(edge_c, "wb"); if (!ef) return 1;
    fprintf(ef, "#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n#include <ctype.h>\n#include <stdbool.h>\nstatic const char *KEEP[] = {");
    int kcnt = 0;
    for (int i = 0; i < ast->step_count; i++) {
        if ((ast->steps[i].kind == STEP_FETCH || ast->steps[i].kind == STEP_MCP_CALL) && ast->steps[i].coalesced_with == -1) {
            for (int f = 0; f < ast->steps[i].field_count; f++) {
                if (kcnt++ > 0) fputc(',', ef);
                emit_c_str(ef, ast->steps[i].fields[f]);
            }
        }
    }
    if (kcnt == 0) fputs("\"\"", ef);
    fputs("};\n#include <stdint.h>\n#include <errno.h>\n",ef);
    if (!emit_edge_json_helpers(ef)) { fclose(ef); return 1; }
    fprintf(ef,
        "static void ws(const char **p){JsonParser jp={.p=*p,.ok=true};jp_ws(&jp);*p=jp.p;}\n"
        "static bool pstr(const char **p,char *o,size_t n){JsonParser jp={.p=*p,.ok=true};bool ok=jp_parse_string(&jp,o,n);*p=jp.p;return ok;}\n"
        "static bool pval(const char **p,int d){JsonParser jp={.p=*p,.ok=true};bool ok=jp_skip_value(&jp,d);*p=jp.p;return ok;}\n"
        "int main(void){size_t cap=131072,len=0;char *buf=malloc(cap),*out=malloc(cap);if(!buf||!out)return 1;size_t n;\n"
        "  while((n=fread(buf+len,1,cap-len-1,stdin))>0){len+=n;if(len+1>=cap)break;}if(ferror(stdin)||len+1>=cap||memchr(buf,0,len)){free(buf);free(out);return 1;}buf[len]='\\0';\n"
        "  const char *p=buf;ws(&p);if(*p!='{'){free(buf);free(out);return 1;}p++;ws(&p);\n"
        "  size_t olen=0;out[olen++]='{';int em=0;\n"
        "  if(*p!='}'){while(true){char k[128]={0};const char *ks=p;if(!pstr(&p,k,sizeof(k))){free(buf);free(out);return 1;}const char *ke=p;\n"
        "    ws(&p);if(*p!=':'){free(buf);free(out);return 1;}p++;ws(&p);const char *vs=p;if(!pval(&p,1)){free(buf);free(out);return 1;}const char *ve=p;\n"
        "    bool keep=false;for(int i=0;i<%d;i++)if(strcmp(KEEP[i],k)==0){keep=true;break;}\n"
        "    if(keep){int w=snprintf(out+olen,cap-olen-4,\"%%s%%.*s:%%.*s\",em++?\",\":\"\",(int)(ke-ks),ks,(int)(ve-vs),vs);if(w<0||olen+(size_t)w+4>=cap){free(buf);free(out);return 1;}olen+=(size_t)w;}\n"
        "    ws(&p);if(*p==','){p++;continue;}if(*p=='}'){p++;break;}free(buf);free(out);return 1;}}else{p++;}\n"
        "  ws(&p);if(*p!='\\0'){free(buf);free(out);return 1;}out[olen++]='}';out[olen]='\\0';puts(out);free(buf);free(out);return 0;}\n", kcnt);
    if (fclose(ef) != 0) return 1;

    const char *cc = getenv("CC"); if (!cc || !*cc) cc = "gcc";
    pid_t pid = fork();
    if (pid == 0) {
        char *argv[] = { (char *)cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-o", edge_bin, edge_c, NULL };
        execvp(cc, argv); _exit(127);
    }
    int status = 0; waitpid(pid, &status, 0);
    if (!(WIFEXITED(status) && WEXITSTATUS(status) == 0)) return 1;
    printf("DUAL_SPLIT_OK: local=%s edge_capsule=%s projected_fields=%d\n", local_bin, edge_bin, kcnt);
    return 0;
}

/* ============================================================================
 * 13. STRICT RECEIPT VERIFIER (R13), CAPACITY-CLOSED CRDT (R08/R09), AUDIT (R20)
 * ============================================================================ */

static int verify_receipt_file(const char *path) {
    size_t rlen = 0;
    char *raw = read_source_strict(path, &rlen);
    if (!raw) return 14;

    /* R13 FIX: Full strict JSON document parse & structural payload verification! */
    JsonParser jp = { .p = raw, .ok = true, .err = {0} };
    jp_ws(&jp);
    if (*jp.p != '{') { free(raw); fprintf(stderr, "[VAYU-E014] Invalid receipt JSON\n"); return 14; }
    jp.p++; jp_ws(&jp);
    bool has_payload = false, has_sha = false;
    char payload[4096] = {0}, stored_hex[128] = {0};
    if (*jp.p != '}') {
        while (true) {
            char k[64] = {0};
            if (!jp_parse_string(&jp, k, sizeof(k))) { free(raw); return 14; }
            jp_ws(&jp); if (*jp.p != ':') { free(raw); return 14; } jp.p++; jp_ws(&jp);
            if (strcmp(k, "payload") == 0) {
                if (has_payload || !jp_parse_string(&jp, payload, sizeof(payload))) { free(raw); return 14; }
                has_payload = true;
            } else if (strcmp(k, "receipt_sha256") == 0) {
                if (has_sha || !jp_parse_string(&jp, stored_hex, sizeof(stored_hex))) { free(raw); return 14; }
                has_sha = true;
            } else {
                free(raw); fprintf(stderr, "[VAYU-E014] Unexpected receipt key '%s'\n", k); return 14;
            }
            jp_ws(&jp);
            if (*jp.p == ',') { jp.p++; continue; }
            if (*jp.p == '}') { jp.p++; break; }
            free(raw); return 14;
        }
    }
    jp_ws(&jp);
    bool eof_ok = (*jp.p == '\0');
    free(raw);
    if (!eof_ok || !has_payload || !has_sha || strlen(stored_hex) != 64) { fprintf(stderr, "[VAYU-E014] Malformed receipt structure\n"); return 14; }
    for (int i = 0; i < 64; i++) if (!isxdigit((unsigned char)stored_hex[i])) return 14;
    if (!strstr(payload, "flow=") || !strstr(payload, "|status=")) { fprintf(stderr, "[VAYU-E014] Incomplete canonical receipt payload\n"); return 14; }

    char calc_hex[65];
    sha256_hex((const uint8_t *)payload, strlen(payload), calc_hex);
    if (strcmp(stored_hex, calc_hex) != 0) { fprintf(stderr, "[VAYU-E014] RECEIPT_TAMPERED\n"); return 14; }
    printf("RECEIPT_VALID: sha256=%s\n", calc_hex);
    return 0;
}

#define CRDT_MAX_KEYS 256
typedef struct { char key[64]; char val[128]; int64_t ts; } CrdtEntry;

static int cmp_crdt_key(const void *a, const void *b) { return strcmp(((const CrdtEntry *)a)->key, ((const CrdtEntry *)b)->key); }

/* R08 FIX: Consistent CRDT_MAX_KEYS (256) on both input and merged output! */
static bool parse_crdt_strict(const char *s, CrdtEntry out[CRDT_MAX_KEYS], int *out_n) {
    if (!s || !*s) return false;
    size_t slen = strlen(s);
    if (s[0] == ',' || s[slen - 1] == ',' || strstr(s, ",,") != NULL) return false;
    char *c = strdup(s); if (!c) return false;
    int n = 0; char *sv = NULL;
    for (char *tok = strtok_r(c, ",", &sv); tok; tok = strtok_r(NULL, ",", &sv)) {
        char *eq = strchr(tok, '='), *at = eq ? strrchr(eq + 1, '@') : NULL;
        if (!eq || !at || eq == tok || at == eq + 1 || at[1] == '\0') { free(c); return false; }
        *eq = '\0'; *at = '\0';
        const char *k = tok, *v = eq + 1, *ts_s = at + 1;
        if (!is_valid_ident(k) || strlen(k) >= 64 || strlen(v) >= 128) { free(c); return false; }
        for (const char *tp = ts_s; *tp; tp++) if (!isdigit((unsigned char)*tp)) { free(c); return false; }
        errno = 0; char *end = NULL;
        long long ts = strtoll(ts_s, &end, 10);
        if (errno == ERANGE || end == ts_s || *end != '\0' || ts < 0) { free(c); return false; }

        bool merged = false;
        for (int i = 0; i < n; i++) {
            if (strcmp(out[i].key, k) == 0) {
                merged = true;
                if (ts > out[i].ts || (ts == out[i].ts && strcmp(v, out[i].val) > 0)) {
                    snprintf(out[i].val, sizeof(out[i].val), "%s", v);
                    out[i].ts = (int64_t)ts;
                }
                break;
            }
        }
        if (!merged) {
            if (n >= CRDT_MAX_KEYS) { free(c); return false; }
            snprintf(out[n].key, sizeof(out[n].key), "%s", k);
            snprintf(out[n].val, sizeof(out[n].val), "%s", v);
            out[n].ts = (int64_t)ts;
            n++;
        }
    }
    free(c);
    if (n == 0) return false;
    *out_n = n;
    return true;
}

static int crdt_merge_cmd(const char *state_a, const char *state_b) {
    CrdtEntry *a = (CrdtEntry *)calloc(CRDT_MAX_KEYS, sizeof(CrdtEntry));
    CrdtEntry *b = (CrdtEntry *)calloc(CRDT_MAX_KEYS, sizeof(CrdtEntry));
    CrdtEntry *merged = (CrdtEntry *)calloc(CRDT_MAX_KEYS, sizeof(CrdtEntry));
    if (!a || !b || !merged) { free(a); free(b); free(merged); return 1; }

    int na = 0, nb = 0;
    if (!parse_crdt_strict(state_a, a, &na) || !parse_crdt_strict(state_b, b, &nb)) {
        free(a); free(b); free(merged);
        fprintf(stderr, "[VAYU-E001] Invalid CRDT state or timestamp\n");
        return 1;
    }
    int nm = 0;
    for (int i = 0; i < na; i++) merged[nm++] = a[i];
    for (int j = 0; j < nb; j++) {
        bool found = false;
        for (int i = 0; i < nm; i++) {
            if (strcmp(merged[i].key, b[j].key) == 0) {
                found = true;
                if (b[j].ts > merged[i].ts || (b[j].ts == merged[i].ts && strcmp(b[j].val, merged[i].val) > 0))
                    merged[i] = b[j];
                break;
            }
        }
        if (!found) {
            if (nm >= CRDT_MAX_KEYS) {
                free(a); free(b); free(merged);
                fprintf(stderr, "[VAYU-E001] CRDT merged state exceeds max capacity (%d keys)\n", CRDT_MAX_KEYS);
                return 1;
            }
            merged[nm++] = b[j];
        }
    }
    qsort(merged, (size_t)nm, sizeof(CrdtEntry), cmp_crdt_key);

    /* R09 FIX: Properly JSON-escape every CRDT key & value! */
    printf("{\"crdt_status\":\"MERGED_CONFLICT_FREE\",\"key_count\":%d,\"full_state\":{", nm);
    for (int i = 0; i < nm; i++) {
        char raw_val[192], k_esc[160], v_esc[400];
        snprintf(raw_val, sizeof(raw_val), "%s@%lld", merged[i].val, (long long)merged[i].ts);
        if (!json_escape_string(merged[i].key, k_esc, sizeof(k_esc)) || !json_escape_string(raw_val, v_esc, sizeof(v_esc))) {
            free(a); free(b); free(merged); return 1;
        }
        printf("%s%s:%s", i ? "," : "", k_esc, v_esc);
    }
    printf("}}\n");
    free(a); free(b); free(merged);
    return 0;
}

/* R20 FIX: Restore `source_sha256` in audit output! */
static int run_audit_vayu(const char *path) {
    size_t slen = 0;
    char *src = read_source_strict(path, &slen); if (!src) return 1;
    FlowAST ast; StaticReport rep;
    int rc = parse_vayu_source(src, slen, &ast); free(src);
    if (rc != 0) return rc;
    rc = static_verify(&ast, &rep);
    if (rc != 0) return rc;

    bool has_wildcard = false, always_false_invar = false;
    for (int i = 0; i < ast.allow_count; i++) if (strchr(ast.allows[i].target, '*') != NULL) has_wildcard = true;

    ValEnv empty_env; memset(&empty_env, 0, sizeof(empty_env));
    int enforceable = 0;
    for (int i = 0; i < ast.invariant_count; i++) {
        Value cv;
        if (eval_expr(ast.invariants[i].expr, &empty_env, false, &cv, NULL, 0)) {
            bool truth = (cv.kind == VAL_BOOL) ? cv.b_val : (cv.i_val != 0);
            if (!truth) always_false_invar = true;
        } else {
            enforceable++;
        }
    }
    if (always_false_invar) {
        printf("{\"audit_type\":\"STATIC_LINT\",\"flow\":\"%s\",\"source_sha256\":\"%s\",\"grade\":\"FAIL\",\"score\":0,\"reason\":\"ALWAYS_FALSE_INVARIANT\"}\n",
               ast.name, ast.source_sha256);
        return 12;
    }
    bool real_budget = ast.budget.has_budget && (ast.budget.has_max_wire || ast.budget.has_max_calls || ast.budget.has_max_rtt);
    int score = 50 + ((!has_wildcard && ast.allow_count > 0) ? 20 : 0) + (real_budget ? 15 : 0) + ((enforceable > 0 && enforceable == ast.invariant_count) ? 15 : 0);
    const char *grade = (score >= 95) ? "A+" : (score >= 85) ? "A" : (score >= 70) ? "B" : "C";
    printf("{\"audit_type\":\"STATIC_LINT\",\"flow\":\"%s\",\"source_sha256\":\"%s\",\"grade\":\"%s\",\"score\":%d,\"enforceable_invariants\":%d,\"real_budget\":%s}\n",
           ast.name, ast.source_sha256, grade, score, enforceable, real_budget ? "true" : "false");
    return 0;
}

static int run_doctor(void) {
    char hex[65]; sha256_hex((const uint8_t *)"abc", 3, hex);
    bool nist_ok = (strcmp(hex, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") == 0);
    printf("{\"vayu_version\":\"%s\",\"engine\":\"%s\",\"zero_python\":true,\"aot_mode\":\"native_ast_c11\",\"self_contained_aot\":true,\"mcp_handshake\":true,\"live_reason_endpoint\":true,\"bounded_dns_pool\":%d,\"lzss_embedded_rt\":true,\"mcp_async_notifs\":true,\"sync_idempotency_key\":true,\"https_tls\":false,\"nist_sha256_kat\":\"%s\"}\n",
           VAYU_VERSION, VAYU_ENGINE, DNS_MAX_INFLIGHT, nist_ok ? "PASS" : "FAIL");
    return nist_ok ? 0 : 1;
}

static int run_self_test(void) {
    double t0 = now_ms(); int p = 0, tot = 8;
    char hex[65]; sha256_hex((const uint8_t *)"abc", 3, hex);
    if (strcmp(hex, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") == 0) p++;
    int64_t r = 0;
    if (!chk_add(INT64_MAX, 1, &r) && !chk_sub(INT64_MIN, 1, &r) && !chk_mul(INT64_MAX, 2, &r) &&
        !chk_div(INT64_MIN, -1, &r) && !chk_mod(INT64_MIN, -1, &r) && !chk_neg(INT64_MIN, &r)) p++;
    Value v; ValEnv env; memset(&env, 0, sizeof(env));
    if (eval_expr("010 + 5", &env, false, &v, NULL, 0) && v.kind == VAL_INT && v.i_val == 15) p++;
    if (!eval_expr("1 < 2 < 3", &env, false, &v, NULL, 0)) p++;
    JsonProp jp[MAX_FIELDS]; int jn = 0; char je[64];
    const char wf[MAX_FIELDS][MAX_IDENT] = {"a"};
    if (json_parse_top_object("{ \"nested\": { \"a\": 3 }, \"a\" : 7 }", wf, 1, jp, &jn, NULL, je, sizeof(je)) && jn == 1 && jp[0].val.i_val == 7) p++;
    if (!json_parse_top_object("{\"a\":1.5}", wf, 1, jp, &jn, NULL, je, sizeof(je))) p++;
    if (json_parse_top_object("{\"a\":\"\\u0041\"}", wf, 1, jp, &jn, NULL, je, sizeof(je)) && jn == 1 && strcmp(jp[0].val.s_val, "A") == 0) p++;
    char esc[64];
    if (json_escape_string("hi\n\"x\"", esc, sizeof(esc)) && strcmp(esc, "\"hi\\n\\\"x\\\"\"") == 0) p++;
    printf("{\"self_test\":\"%s\",\"passed\":%d,\"total\":%d,\"time_ms\":%.4f}\n",
           (p == tot) ? "SELF_TEST_ALL_PASS" : "SELF_TEST_FAIL", p, tot, now_ms() - t0);
    return (p == tot) ? 0 : 1;
}

static volatile sig_atomic_t g_daemon_stop = 0;
static void handle_daemon_sig(int sig) { (void)sig; g_daemon_stop = 1; }

int main(int argc, char **argv) {
    signal(SIGPIPE, SIG_IGN);
    if (argc < 2) { fprintf(stderr, "VAYU v%s (Engine %s) Native Compiler & Runtime\n", VAYU_VERSION, VAYU_ENGINE); return 1; }
    const char *cmd = argv[1];

    if (strcmp(cmd, "doctor") == 0) { if (argc != 2) return 1; return run_doctor(); }
    if (strcmp(cmd, "self-test") == 0) { if (argc != 2) return 1; return run_self_test(); }
    if (strcmp(cmd, "verify-receipt") == 0) { if (argc != 3) return 1; return verify_receipt_file(argv[2]); }
    if (strcmp(cmd, "crdt-merge") == 0) { if (argc != 4) return 1; return crdt_merge_cmd(argv[2], argv[3]); }
    if (strcmp(cmd, "audit") == 0) { if (argc != 3) return 1; return run_audit_vayu(argv[2]); }
    if (strcmp(cmd, "flush-offline") == 0) {
        if (argc != 3) return 1;
        char qpath[512], tmp_path[512], quar_path[512];
        snprintf(qpath, sizeof(qpath), "%s/offline_queue.log", argv[2]);
        snprintf(tmp_path, sizeof(tmp_path), "%s/offline_queue.tmp", argv[2]);
        snprintf(quar_path, sizeof(quar_path), "%s/offline_queue.quarantine", argv[2]);
        char lock_path[512]; snprintf(lock_path, sizeof(lock_path), "%s/offline_queue.lock", argv[2]);
        int lfd = queue_lock(lock_path);
        if (lfd < 0) { fprintf(stderr,"[VAYU-E015] Offline queue lock failure\n"); return 15; }
        FILE *f = fopen(qpath, "rb");
        if (!f) { int saved_errno=errno; (void)flock(lfd, LOCK_UN); close(lfd); if(saved_errno!=ENOENT) return 15; printf("{\"offline_flush\":\"EMPTY\",\"flushed\":0,\"remaining\":0,\"quarantined\":0}\n"); return 0; }
        FILE *tf = fopen(tmp_path, "wb");
        if (!tf) { fclose(f); if (lfd >= 0) { (void)flock(lfd, LOCK_UN); close(lfd); } return 15; }
        char *line=NULL;size_t linecap=0;ssize_t nr;int flushed=0,remaining=0,quarantined=0;
        bool write_ok=true;
        while((nr=getline(&line,&linecap,f))>=0){
            size_t orig_len=(size_t)nr;char *orig=malloc(orig_len+1);
            if(!orig){write_ok=false;break;}memcpy(orig,line,orig_len+1);
            bool binary=memchr(line,0,orig_len)!=NULL;
            char *clean=trim_inplace(line);
            if(!binary && !*clean){free(orig);continue;}
            char op_key_buf[33] = {0};
            char *rec_start = clean;
            if (!binary && strncmp(clean, "OP:", 3) == 0 && strlen(clean) > 36 && clean[35] == ' ') {
                bool hex_ok = true;
                for (int hi = 0; hi < 32; hi++) if (!isxdigit((unsigned char)clean[3 + hi])) { hex_ok = false; break; }
                if (hex_ok) { memcpy(op_key_buf, clean + 3, 32); op_key_buf[32] = '\0'; rec_start = clean + 36; }
            }
            bool is_delta=false;
            if(op_key_buf[0] && !strncmp(rec_start,"DELTA ",6)){is_delta=true;rec_start+=6;}
            char *sp = strchr(rec_start, ' ');
            bool valid_rec = (!binary && orig_len < 2048 && sp != NULL && strncmp(rec_start, "http://", 7) == 0);
            if (valid_rec) {
                *sp = '\0';
                const char *body = sp + 1;
                JsonParser jp = { .p = body, .ok = true, .err = {0} };
                if (!jp_skip_value(&jp, 1)) valid_rec = false;
                else { jp_ws(&jp); if (*jp.p != '\0') valid_rec = false; }
            }
            if (!valid_rec) {
                /* R15 FIX: NEVER silently drop malformed records — quarantine AND preserve! */
                FILE *qf = fopen(quar_path, "ab");
                bool quarantine_ok=qf && fwrite(orig,1,orig_len,qf)==orig_len;
                if(quarantine_ok && orig_len && orig[orig_len-1]!='\n')quarantine_ok=fputc('\n',qf)!=EOF;
                if(qf){if(fflush(qf)!=0 || fsync(fileno(qf))!=0)quarantine_ok=false;if(fclose(qf)!=0)quarantine_ok=false;}
                if(quarantine_ok)quarantine_ok=fsync_parent_dir(quar_path);
                if(!quarantine_ok)write_ok=false;
                if(fwrite(orig,1,orig_len,tf)!=orig_len)write_ok=false;
                if(orig_len && orig[orig_len-1]!='\n' && fputc('\n',tf)==EOF)write_ok=false;
                free(orig);quarantined++;remaining++;continue;
            }
            char rbody[512]; int st=0,hrc=-1;char dpath[512];
            /* Pending records already written to the replacement queue precede this one. */
            int earlier=fflush(tf)==0?queue_pending_url(tmp_path,rec_start):-1;
            if(earlier<0){write_ok=false;free(orig);break;}
            if(!earlier && delta_state_path(dpath,sizeof(dpath),argv[2],rec_start) && invalidate_delta_state(dpath)){
                SharedBudget sb;budget_init(&sb,NULL,now_ms());
                hrc=native_tcp_http_request("POST",rec_start,NULL,NULL,NULL,sp+1,op_key_buf[0]?op_key_buf:NULL,is_delta,&sb,&st,NULL,0,rbody,sizeof(rbody),NULL,NULL);
                budget_destroy(&sb);
                if(hrc==0 && st>=200 && st<300)(void)cas_write_blob_atomic(dpath,wall_ms()+86400000LL,sp+1);
            }
            if(hrc==0 && st>=200 && st<300)flushed++;
            else {remaining++;if(fwrite(orig,1,orig_len,tf)!=orig_len)write_ok=false;if(orig_len && orig[orig_len-1]!='\n' && fputc('\n',tf)==EOF)write_ok=false;}
            free(orig);
        }
        free(line);
        if(ferror(f)||!feof(f))write_ok=false;
        if(fclose(f)!=0)write_ok=false;
        if (fflush(tf) != 0 || fsync(fileno(tf)) != 0) write_ok = false;
        if (fclose(tf) != 0) write_ok = false;
        if (!write_ok) { remove(tmp_path); if (lfd >= 0) { (void)flock(lfd, LOCK_UN); close(lfd); } fprintf(stderr, "[VAYU-E015] Offline queue write failure\n"); return 15; }
        if (remaining == 0) { if(remove(qpath)!=0 || remove(tmp_path)!=0 || !fsync_parent_dir(qpath)) { close(lfd); return 15; } }
        else if (rename(tmp_path, qpath) != 0) { if (lfd >= 0) { (void)flock(lfd, LOCK_UN); close(lfd); } fprintf(stderr, "[VAYU-E015] Offline queue rename failure\n"); return 15; }
        else if (!fsync_parent_dir(qpath)) { close(lfd); return 15; }
        if (lfd >= 0) { (void)flock(lfd, LOCK_UN); close(lfd); }
        const char *status = (quarantined > 0) ? "ERROR" : (remaining > 0) ? "PARTIAL" : "OK";
        printf("{\"offline_flush\":\"%s\",\"flushed\":%d,\"remaining\":%d,\"quarantined\":%d}\n", status, flushed, remaining, quarantined);
        return (quarantined > 0 || remaining > 0) ? 15 : 0;
    }

    if (argc < 3) { fprintf(stderr, "[VAYU-E001] Missing required file argument\n"); return 1; }
    size_t slen = 0;
    char *src = read_source_strict(argv[2], &slen);
    if (!src) { fprintf(stderr, "Cannot open or invalid source file: %s\n", argv[2]); return 1; }
    FlowAST ast; int rc = parse_vayu_source(src, slen, &ast);
    free(src);
    if (rc != 0) return rc;
    StaticReport rep; rc = static_verify(&ast, &rep);
    if (rc != 0) return rc;

    if (strcmp(cmd, "check") == 0) {
        if (argc != 3) { fprintf(stderr, "[VAYU-E001] Unexpected extra arguments\n"); return 1; }
        printf("CHECK_PASS: flow=%s allowed=%d unique_fetches=%d unique_mcps=%d coalesced=%d est_wire_bytes=%lld invariants=%d\n",
               ast.name, ast.allow_count, rep.unique_fetch_calls, rep.unique_mcp_calls,
               rep.coalesced_count, (long long)rep.estimated_wire_bytes, ast.invariant_count);
        return 0;
    }
    if (strcmp(cmd, "simulate") == 0) {
        if (argc != 3) return 1;
        printf("SIMULATE_PASS: flow=%s total_calls=%d coalesced=%d est_wire=%lldB invariants=%d\n",
               ast.name, rep.unique_fetch_calls + rep.unique_mcp_calls + rep.sync_calls + rep.pipe_calls,
               rep.coalesced_count, (long long)rep.estimated_wire_bytes, ast.invariant_count);
        return 0;
    }
    if (strcmp(cmd, "run") == 0) {
        const char *cache_dir = NULL, *ckpt_dir = NULL, *receipt_path = NULL;
        bool fail_before_pipe = false, live_http = false;
        for (int i = 3; i < argc; i++) {
            if (strcmp(argv[i], "--cache") == 0) { if (i + 1 >= argc) return 1; cache_dir = argv[++i]; }
            else if (strcmp(argv[i], "--checkpoint") == 0) { if (i + 1 >= argc) return 1; ckpt_dir = argv[++i]; }
            else if (strcmp(argv[i], "--receipt") == 0) { if (i + 1 >= argc) return 1; receipt_path = argv[++i]; }
            else if (strcmp(argv[i], "--simulate-crash") == 0) fail_before_pipe = true;
            else if (strcmp(argv[i], "--live-http") == 0) live_http = true;
            else { fprintf(stderr, "[VAYU-E001] Unknown CLI option '%s'\n", argv[i]); return 1; }
        }
        if(same_file_path(argv[2],receipt_path))return 1;
        return run_native_flow(&ast, &rep, cache_dir, ckpt_dir, receipt_path, fail_before_pipe, live_http);
    }
    if (strcmp(cmd, "build") == 0) {
        const char *out_bin = NULL, *emit_c = NULL;
        for (int i = 3; i < argc; i++) {
            if (strcmp(argv[i], "-o") == 0) { if (i + 1 >= argc) return 1; out_bin = argv[++i]; }
            else if (strcmp(argv[i], "--emit-c") == 0) { if (i + 1 >= argc) return 1; emit_c = argv[++i]; }
            else return 1;
        }
        if (!out_bin || same_file_path(argv[2],out_bin) || same_file_path(argv[2],emit_c)) return 1;
        return aot_build_binary(&ast, &rep, out_bin, emit_c);
    }
    if (strcmp(cmd, "split") == 0) {
        if (argc != 5 || strcmp(argv[3], "-o") != 0) return 1;
        return dual_target_split_build(&ast, &rep, argv[4]);
    }
    if (strcmp(cmd, "daemon") == 0) {
        const char *cache_dir = NULL, *ckpt_dir = NULL;
        int64_t every_ms = 100; int cycles = 3; bool live_http = false;
        for (int i = 3; i < argc; i++) {
            if (strcmp(argv[i], "--cache") == 0) { if (i + 1 >= argc) return 1; cache_dir = argv[++i]; }
            else if (strcmp(argv[i], "--checkpoint") == 0) { if (i + 1 >= argc) return 1; ckpt_dir = argv[++i]; }
            else if (strcmp(argv[i], "--every") == 0) { if (i + 1 >= argc || !parse_time_ms(argv[++i], &every_ms, false)) return 1; }
            else if (strcmp(argv[i], "--cycles") == 0) { if (i + 1 >= argc || !parse_nonneg_int(argv[++i], &cycles)) return 1; }
            else if (strcmp(argv[i], "--live-http") == 0) live_http = true;
            else { fprintf(stderr, "[VAYU-E001] Unknown daemon option '%s'\n", argv[i]); return 1; }
        }
        g_daemon_stop = 0;
        signal(SIGINT, handle_daemon_sig);
        signal(SIGTERM, handle_daemon_sig);
        double t0 = now_ms(); int completed = 0;
        while (!g_daemon_stop && (cycles <= 0 || completed < cycles)) {
            int drc = run_native_flow(&ast, &rep, cache_dir, ckpt_dir, NULL, false, live_http);
            if (drc != 0) return drc;
            completed++;
            if (cycles > 0 && completed >= cycles) break;
            if (every_ms > 0) {
                struct timespec slp = { every_ms / 1000, (every_ms % 1000) * 1000000L };
                nanosleep(&slp, NULL);
            }
        }
        printf("{\"daemon\":\"STOPPED_CLEAN\",\"flow\":\"%s\",\"cycles_completed\":%d,\"total_elapsed_ms\":%.3f}\n",
               ast.name, completed, now_ms() - t0);
        return 0;
    }
    fprintf(stderr, "[VAYU-E001] Unknown command '%s'\n", cmd);
    return 1;
}
