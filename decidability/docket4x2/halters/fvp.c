// fvp SPEC L CAP LQ LS RQ RS: over every start of span L, the most visits to configurations with
// state in LQ (letters), head symbol LS, left half blank; and with state in RQ, head RS, right half blank.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int W[4][2], Dm[4][2], Q[4][2], H[4][2], m;
static void parse(const char *s) { int q = 0, k = 0; for (const char *p = s; *p;) { if (*p == '_') { q++; k = 0; p++; continue; } if (p[0] == '-') H[q][k] = 1; else { H[q][k] = 0; W[q][k] = p[0] - '0'; Dm[q][k] = p[1] == 'L' ? -1 : 1; Q[q][k] = p[2] - 'A'; } k++; p += 3; } m = q + 1; }
#define TL 8192
static unsigned char tape[TL];
int main(int argc, char **argv) {
  parse(argv[1]); int L = atoi(argv[2]); long cap = atol(argv[3]);
  int lq[4] = {0}, rq[4] = {0}; for (char *p = argv[4]; *p; p++) lq[*p - 'A'] = 1; for (char *p = argv[6]; *p; p++) rq[*p - 'A'] = 1;
  int ls = atoi(argv[5]), rs = atoi(argv[7]);
  int bl = 0, br = 0; char dl[600] = "", dr[600] = "";
  long NS = argc > 8 ? atol(argv[8]) : 0; unsigned long long rs_ = 88172645463325252ULL; unsigned long long wbits[4];
  long total = NS ? NS : (1L << L) * L * m;
  for (long it = 0; it < total; it++) { long w; int h, q0; unsigned char cells[256];
    if (NS) { for (int i = 0; i < L; i++) { rs_ ^= rs_ << 13; rs_ ^= rs_ >> 7; rs_ ^= rs_ << 17; cells[i] = (rs_ >> 11) & 1; } rs_ ^= rs_ << 13; rs_ ^= rs_ >> 7; rs_ ^= rs_ << 17; h = (rs_ >> 3) % L; q0 = (rs_ >> 20) % m; w = 0; }
    else { w = it / (L * m); h = (it / m) % L; q0 = it % m; for (int i = 0; i < L; i++) cells[i] = (w >> i) & 1; }
    memset(tape, 0, TL); int base = TL / 2;
    for (int i = 0; i < L; i++) tape[base + i] = cells[i];
    int pos = base + h, q = q0, nl = 0, nr = 0, cl = 0, cr = 0;
    for (int i = 0; i < L; i++) if (tape[base + i]) { if (base + i < pos) cl++; if (base + i > pos) cr++; }
    long t;
    for (t = 0; t < cap; t++) {
      int s = tape[pos];
      if (cl == 0 && lq[q] && s == ls) nl++;
      if (cr == 0 && rq[q] && s == rs) nr++;
      if (H[q][s]) break;
      tape[pos] = W[q][s];
      if (Dm[q][s] > 0) { cl += W[q][s]; cr -= tape[pos + 1]; } else { cr += W[q][s]; cl -= tape[pos - 1]; }
      pos += Dm[q][s]; q = Q[q][s];
      if (pos < 2 || pos > TL - 3) { t = cap; break; }
    }
    if (t >= cap) continue;
    char buf[600]; char *d = buf; d += sprintf(d, "%c:", 'A' + q0);
    for (int i = 0; i < L; i++) { if (i == h) d += sprintf(d, "[%d]", cells[i]); else d += sprintf(d, "%d", cells[i]); }
    if (nl > bl) { bl = nl; strcpy(dl, buf); }
    if (nr > br) { br = nr; strcpy(dr, buf); }
  }
  printf("L=%d left %d (%s)  right %d (%s)\n", L, bl, dl, br, dr);
  return 0;
}
