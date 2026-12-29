// one SPEC CONFIG CAP [report]: run one configuration (e.g. C:0110[1]01) for up to CAP steps on
// a large tape, printing the extent every `report` steps and the result.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int W[4][2], Dm[4][2], Q[4][2], H[4][2];
static void parse(const char *s) {
  int q = 0, k = 0;
  for (const char *p = s; *p;) {
    if (*p == '_') { q++; k = 0; p++; continue; }
    if (p[0] == '-') H[q][k] = 1;
    else { H[q][k] = 0; W[q][k] = p[0] - '0'; Dm[q][k] = p[1] == 'L' ? -1 : 1; Q[q][k] = p[2] - 'A'; }
    k++; p += 3;
  }
}
#define TL (1L << 26)
int main(int argc, char **argv) {
  parse(argv[1]);
  const char *c = argv[2];
  long cap = atol(argv[3]);
  long rep = argc > 4 ? atol(argv[4]) : 0;
  unsigned char *tape = calloc(TL, 1);
  long base = TL / 2, pos = base, i = base;
  int q = c[0] - 'A';
  for (const char *p = c + 2; *p; p++) {
    if (*p == '[') { pos = i; continue; }
    if (*p == ']') continue;
    tape[i++] = *p - '0';
  }
  long lo = base, hi = i - 1;
  for (long t = 0; t < cap; t++) {
    int s = tape[pos];
    if (H[q][s]) { printf("halt after %ld steps, extent [%ld, %ld]\n", t + 1, lo - base, hi - base); return 0; }
    tape[pos] = W[q][s]; pos += Dm[q][s]; q = Q[q][s];
    if (pos < lo) lo = pos;
    if (pos > hi) hi = pos;
    if (pos <= 0 || pos >= TL - 1) { printf("off tape at %ld\n", t); return 0; }
    if (rep && (t + 1) % rep == 0) printf("t=%ld extent [%ld, %ld] width %ld\n", t + 1, lo - base, hi - base, hi - lo + 1);
  }
  printf("no halt in %ld steps, extent [%ld, %ld]\n", cap, lo - base, hi - base);
  return 0;
}
