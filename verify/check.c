/* Exact check of the 26-body assembly, by a different route than check.py.
   Blocking: signs of the seven 6x6 minors, by Laplace expansion in 128-bit integers.
   Covering: every one of the 2^25 - 1 splits is visited and counted.
   usage: ./check datadir                                                        */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 26
#define SCALE 1000000LL
typedef __int128 i128;
typedef int64_t i64;

static i64 body[N][64][3];
static int size[N], ncontacts;
static struct { int i, j; i64 x[3], n[3]; } con[400];
static char line[512];

#define need(ok, msg) do { if (!(ok)) { printf("REJECTED: %s\n", msg); exit(1); } } while (0)
static FILE *open_data(const char *dir, const char *name) {
    char path[4096];
    snprintf(path, sizeof path, "%s/%s", dir, name);
    FILE *f = fopen(path, "r");
    need(f != NULL, name);
    return f;
}
static int next(FILE *f) {
    while (fgets(line, sizeof line, f))
        if (line[0] != '#' && line[0] != '\n') return 1;
    return 0;
}
static i128 dot(const i64 *a, const i64 *b) {
    return (i128)a[0] * b[0] + (i128)a[1] * b[1] + (i128)a[2] * b[2];
}
static void range(int k, const i64 *n, i128 *lo, i128 *hi) {
    *lo = *hi = dot(body[k][0], n);
    for (int p = 1; p < size[k]; p++) {
        i128 d = dot(body[k][p], n);
        if (d < *lo) *lo = d;
        if (d > *hi) *hi = d;
    }
}
static int has_point(int k, const i64 *p) {
    for (int q = 0; q < size[k]; q++)
        if (!memcmp(body[k][q], p, 3 * sizeof(i64))) return 1;
    return 0;
}
static i128 det3(i64 r[7][6], const int *s, int c) {
    const i64 *a = r[s[0]] + c, *b = r[s[1]] + c, *d = r[s[2]] + c;
    return a[0] * ((i128)b[1] * d[2] - (i128)b[2] * d[1])
         - a[1] * ((i128)b[0] * d[2] - (i128)b[2] * d[0])
         + a[2] * ((i128)b[0] * d[1] - (i128)b[1] * d[0]);
}
/* Sign of the determinant without row "skip": Laplace expansion along the first three
   columns. The input limits |n| < 2^16 and |x| < 2^17 give torques below 2^34, so the two
   3x3 factors are below 2^51 and 2^105. The second factor is split at bit 40, which keeps
   both partial sums far below 2^127. No rounding and no overflow can occur. */
static int minor_sign(i64 r[7][6], int skip) {
    int id[6], m = 0;
    for (int k = 0; k < 7; k++) if (k != skip) id[m++] = k;
    const i128 unit = (i128)1 << 40;
    i128 high = 0, low = 0;
    for (int set = 0; set < 64; set++) {
        if (__builtin_popcount(set) != 3) continue;
        int a[3], b[3], na = 0, nb = 0, odd = 0;
        for (int k = 0; k < 6; k++) {
            if (set >> k & 1) { a[na++] = id[k]; odd += nb; }
            else b[nb++] = id[k];
        }
        i128 u = det3(r, a, 0), v = det3(r, b, 3);
        if (odd & 1) u = -u;
        high += u * (v / unit);
        low += u * (v % unit);
    }
    high += low / unit;
    low %= unit;
    /* |low| < unit, so the sign is that of high unless high is zero */
    if (high) return high > 0 ? 1 : -1;
    return (low > 0) - (low < 0);
}

int main(int argc, char **argv) {
    need(argc == 2, "usage: check datadir");
    /* bodies */
    FILE *f = open_data(argv[1], "bodies.txt");
    for (int k = 0; k < N; k++) {
        int id, m;
        need(next(f) && sscanf(line, "body %d %d", &id, &m) == 2 && id == k && m > 0 && m <= 64, "body header");
        size[k] = m;
        for (int p = 0; p < m; p++) {
            long long a, b, c;
            need(next(f) && sscanf(line, "%lld %lld %lld", &a, &b, &c) == 3, "point");
            need(llabs(a) < 1LL << 40 && llabs(b) < 1LL << 40 && llabs(c) < 1LL << 40, "point size");
            body[k][p][0] = a; body[k][p][1] = b; body[k][p][2] = c;
        }
    }
    need(!next(f), "extra data after the bodies");
    fclose(f);
    /* contacts and separated pairs */
    static char seen[N][N];
    int pairs = 0;
    f = open_data(argv[1], "contacts.txt");
    while (next(f)) {
        long long v[8];
        need(ncontacts < 400 && sscanf(line, "%lld %lld %lld %lld %lld %lld %lld %lld",
             v, v + 1, v + 2, v + 3, v + 4, v + 5, v + 6, v + 7) == 8, "contact line");
        need(0 <= v[0] && v[0] < v[1] && v[1] < N, "contact bodies");
        for (int c = 2; c < 8; c++) need(llabs(v[c]) < (c < 5 ? 1LL << 17 : 1LL << 16), "contact size");
        int i = con[ncontacts].i = (int)v[0], j = con[ncontacts].j = (int)v[1];
        i64 *x = con[ncontacts].x, *n = con[ncontacts].n;
        for (int c = 0; c < 3; c++) { x[c] = v[2 + c]; n[c] = v[5 + c]; }
        ncontacts++;
        need((n[0] || n[1] || n[2]) && !seen[i][j]++, "contact record");
        pairs++;
        for (int c = 0; c < 3; c++) for (int s = -1; s < 2; s += 2) {
            i64 p[3];
            p[c] = SCALE * x[c];
            p[(c + 1) % 3] = SCALE * x[(c + 1) % 3] - s * n[(c + 2) % 3];
            p[(c + 2) % 3] = SCALE * x[(c + 2) % 3] + s * n[(c + 1) % 3];
            need(has_point(i, p) && has_point(j, p), "patch point missing");
        }
        i128 a, b, c, d;
        range(i, n, &a, &b); range(j, n, &c, &d);
        need(a < b && b == c && c < d && b == (i128)SCALE * dot(x, n), "contact plane");
    }
    fclose(f);
    f = open_data(argv[1], "separations.txt");
    while (next(f)) {
        long long i, j, u[3];
        need(sscanf(line, "%lld %lld %lld %lld %lld", &i, &j, u, u + 1, u + 2) == 5, "separation line");
        need(0 <= i && i < j && j < N && !seen[i][j]++, "separation record");
        for (int c = 0; c < 3; c++) need(llabs(u[c]) < 1LL << 20, "separation size");
        i64 n[3] = {u[0], u[1], u[2]};
        pairs++;
        i128 a, b, c, d;
        range((int)i, n, &a, &b); range((int)j, n, &c, &d);
        need(b < c, "strict separation");
    }
    fclose(f);
    need(pairs == N * (N - 1) / 2, "some pair is not treated");
    printf("geometry ok: %d bodies, %d contacts\n", N, ncontacts);
    /* certificate; a split is stored with body N-1 on the fixed side */
    uint8_t *count = calloc(1u << (N - 1), 1);
    need(count != NULL, "memory");
    int classes = 0;
    f = open_data(argv[1], "certificate.txt");
    while (next(f)) {
        char s[64];
        int id[7];
        need(sscanf(line, "%63s %d %d %d %d %d %d %d", s, id, id + 1, id + 2, id + 3, id + 4, id + 5, id + 6) == 8
             && strlen(s) == N, "certificate line");
        uint32_t moving = 0, open = 0;
        for (int b = 0; b < N; b++) {
            need(s[b] == 'M' || s[b] == 'F' || s[b] == '*', "certificate letter");
            if (s[b] == 'M') moving |= 1u << b;
            if (s[b] == '*') open |= 1u << b;
        }
        i64 r[7][6];
        for (int k = 0; k < 7; k++) {
            need(id[k] >= 0 && id[k] < ncontacts, "contact number");
            const i64 *x = con[id[k]].x, *n = con[id[k]].n;
            char a = s[con[id[k]].i], b = s[con[id[k]].j];
            need((a == 'M' && b == 'F') || (a == 'F' && b == 'M'), "contact does not cross the split");
            for (int c = 0; c < 3; c++) {
                int d = (c + 1) % 3, e = (c + 2) % 3;
                i64 t = x[d] * n[e] - x[e] * n[d];
                r[k][c] = a == 'M' ? n[c] : -n[c];
                r[k][c + 3] = a == 'M' ? t : -t;
            }
        }
        int first = minor_sign(r, 0);
        need(first != 0, "a minor vanishes");
        for (int k = 1; k < 7; k++)
            need(minor_sign(r, k) == ((k & 1) ? -first : first), "signs of the minors");
        const uint32_t all = (1u << N) - 1, half = (1u << (N - 1)) - 1;
        for (uint32_t sub = open;; sub = (sub - 1) & open) {
            uint32_t m = moving | sub;
            if (m >> (N - 1) & 1) m = all & ~m;
            need(m <= half && count[m] == 0, "split covered twice");
            count[m] = 1;
            if (!sub) break;
        }
        classes++;
    }
    fclose(f);
    need(count[0] == 0, "trivial split");
    uint32_t total = 0;
    for (uint32_t m = 1; m < 1u << (N - 1); m++) {
        need(count[m] == 1, "split not covered");
        total++;
    }
    printf("certificate ok: %d classes, all %u splits visited, each blocked and covered once\nACCEPTED\n", classes, total);
    free(count);
    return 0;
}
