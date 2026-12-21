/* Rolling binary blocks for the cross-check. C11, unsigned arithmetic. */
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

static uint32_t bit(const unsigned char *p, uint64_t i)
{
    return (p[i / 8] >> (7 - (i % 8))) & 1u;
}

static uint32_t first_word(const unsigned char *p, uint64_t i)
{
    uint32_t v = 0;
    for (unsigned j = 0; j < 32; ++j) v = (v << 1) | bit(p, i+j);
    return v;
}

static unsigned char *read_root(const char *path, size_t n)
{
    FILE *fp = fopen(path, "rb");
    if (!fp) return NULL;
    unsigned char *p = malloc(n);
    int ok = p && fread(p, 1, n, fp) == n && getc(fp) == EOF && !ferror(fp);
    fclose(fp);
    if (!ok) { free(p); return NULL; }
    return p;
}

int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    uint64_t last = strtoull(argv[1], NULL, 10);
    uint64_t nbytes = strtoull(argv[2], NULL, 10);
    if (last < 10000 || last > 1000000000 || nbytes > 100000000 ||
        8*nbytes < (2*last)/3 + 33) return 3;
    unsigned char *root[3] = { NULL, read_root(argv[3], (size_t)nbytes),
                                    read_root(argv[4], (size_t)nbytes) };
    if (!root[1] || !root[2]) return 4;
    uint64_t count = 0;
    const uint64_t Q = UINT64_C(1) << 32;
    const uint64_t radius = 40*Q;
    for (uint64_t s = 1; s <= 2; ++s) {
        const unsigned char *a = root[s], *b = root[3-s];
        uint64_t i = 34, k = 66+s;
        uint32_t E = first_word(a, i), F = first_word(b, k);
        for (uint64_t n = 99+s; n <= last; n += 3) {
            if (n <= 10001)
                printf("W %" PRIu64 " %" PRIu32 " %" PRIu32 "\n", n, E, F);
            for (int j = -1; j <= 2; ++j) {
                /* Q^2 = 2^64. Reduction modulo Q^2 is automatic. */
                uint64_t u = E - (uint64_t)j * Q;
                uint64_t x = 3 * ((uint64_t)F * Q + u*u);
                if (x <= radius || (UINT64_C(0)-x) <= radius)
                    printf("H %" PRIu64 " %d\n", n, j);
                ++count;
            }
            if (n+3 <= last) {
                E = (E << 1) | bit(a, i+32);
                F = (F << 2) | (bit(b, k+32) << 1) | bit(b, k+33);
                ++i;
                k += 2;
            }
        }
    }
    printf("C %" PRIu64 "\n", count);
    free(root[1]);
    free(root[2]);
    return ferror(stdout) ? 5 : 0;
}
