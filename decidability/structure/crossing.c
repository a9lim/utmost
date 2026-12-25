// Window test for bounded crossing, (2,3) machines.
//
//   cc -O2 -o crossing crossing.c
//   ./crossing K < machines.txt      prints "<machine> <left> <right>"
//
// A window is 2K cells, K on each side of one boundary. A node is (contents
// of the window, head position inside it, state). From a node the machine
// takes one step. If the head stays inside, that is an inner edge, marked
// when it crosses the central boundary leftward or rightward. If the head
// leaves the window, the contents stay as they are until it comes back, which
// it can only do from the side it left and by a move toward the window; the
// node then gets one outer edge per state that such a move can lead to.
//
// <left> is 1 when no strongly connected component holds both a leftward
// central crossing and an outer edge, <right> likewise for rightward
// crossings. Either one bounds the number of times a halting computation
// crosses any boundary (2x3-structure.md, case C7). The one-cell test of case
// C3 is in cases.py.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int K, W, NC, NN;
static int tw[2][3], td[2][3], tn[2][3], th[2][3];
static int *pw, *eto, *ecnt, *idx, *low, *comp, *stk, *cs_node, *cs_edge;
static unsigned char *efl, *onstk, *sflag;

static void parse(const char *s) {
  for (int q = 0; q < 2; q++)
    for (int x = 0; x < 3; x++) {
      const char *c = s + q * 10 + x * 3;
      th[q][x] = (c[0] == '-');
      if (th[q][x]) continue;
      tw[q][x] = c[0] - '0';
      td[q][x] = (c[1] == 'R');
      tn[q][x] = c[2] - 'A';
    }
}

int main(int argc, char **argv) {
  if (argc < 2 || (K = atoi(argv[1])) < 1 || K > 5) {
    fprintf(stderr, "usage: crossing K < machines   (1 <= K <= 5)\n");
    return 2;
  }
  W = 2 * K;
  pw = malloc(sizeof(int) * (W + 1));
  pw[0] = 1;
  for (int i = 1; i <= W; i++) pw[i] = pw[i - 1] * 3;
  NC = pw[W];
  NN = NC * W * 2;
  eto = malloc(sizeof(int) * NN * 2);
  efl = malloc(NN * 2);
  ecnt = malloc(sizeof(int) * NN);
  idx = malloc(sizeof(int) * NN);
  low = malloc(sizeof(int) * NN);
  comp = malloc(sizeof(int) * NN);
  stk = malloc(sizeof(int) * NN);
  cs_node = malloc(sizeof(int) * NN);
  cs_edge = malloc(sizeof(int) * NN);
  onstk = malloc(NN);
  sflag = malloc(NN);
  char line[64];
  while (fgets(line, sizeof line, stdin)) {
    if (strlen(line) < 19) continue;
    line[19] = 0;
    parse(line);
    int tgt[2][2] = {{0, 0}, {0, 0}};  // tgt[direction][state]
    for (int q = 0; q < 2; q++)
      for (int x = 0; x < 3; x++)
        if (!th[q][x]) tgt[td[q][x]][tn[q][x]] = 1;
    for (int c = 0; c < NC; c++)
      for (int p = 0; p < W; p++)
        for (int q = 0; q < 2; q++) {
          int u = (c * W + p) * 2 + q;
          ecnt[u] = 0;
          int x = (c / pw[p]) % 3;
          if (th[q][x]) continue;
          int c2 = c + (tw[q][x] - x) * pw[p];
          int q2 = tn[q][x];
          int p2 = p + (td[q][x] ? 1 : -1);
          if (p2 >= 0 && p2 < W) {
            unsigned char f = 0;
            if (p == K && p2 == K - 1) f |= 1;  // central crossing, leftward
            if (p == K - 1 && p2 == K) f |= 2;  // central crossing, rightward
            eto[u * 2] = (c2 * W + p2) * 2 + q2;
            efl[u * 2] = f;
            ecnt[u] = 1;
          } else {
            int back = p2 < 0 ? 0 : W - 1;  // cell of re-entry
            int dir = p2 < 0 ? 1 : 0;       // direction of the move that re-enters
            for (int r = 0; r < 2; r++)
              if (tgt[dir][r]) {
                eto[u * 2 + ecnt[u]] = (c2 * W + back) * 2 + r;
                efl[u * 2 + ecnt[u]] = 4;  // outer edge
                ecnt[u]++;
              }
          }
        }
    // Tarjan, iterative.
    int counter = 0, ncomp = 0, sp = 0;
    for (int i = 0; i < NN; i++) {
      idx[i] = -1;
      onstk[i] = 0;
    }
    for (int s0 = 0; s0 < NN; s0++) {
      if (idx[s0] >= 0) continue;
      int cp = 0;
      cs_node[0] = s0;
      cs_edge[0] = 0;
      idx[s0] = low[s0] = counter++;
      stk[sp++] = s0;
      onstk[s0] = 1;
      while (cp >= 0) {
        int u = cs_node[cp];
        if (cs_edge[cp] < ecnt[u]) {
          int v = eto[u * 2 + cs_edge[cp]++];
          if (idx[v] < 0) {
            idx[v] = low[v] = counter++;
            stk[sp++] = v;
            onstk[v] = 1;
            cp++;
            cs_node[cp] = v;
            cs_edge[cp] = 0;
          } else if (onstk[v] && idx[v] < low[u]) {
            low[u] = idx[v];
          }
        } else {
          if (low[u] == idx[u]) {
            int v;
            do {
              v = stk[--sp];
              onstk[v] = 0;
              comp[v] = ncomp;
            } while (v != u);
            ncomp++;
          }
          cp--;
          if (cp >= 0 && low[u] < low[cs_node[cp]]) low[cs_node[cp]] = low[u];
        }
      }
    }
    memset(sflag, 0, ncomp);
    for (int u = 0; u < NN; u++)
      for (int e = 0; e < ecnt[u]; e++)
        if (comp[u] == comp[eto[u * 2 + e]]) sflag[comp[u]] |= efl[u * 2 + e];
    int badL = 0, badR = 0;
    for (int c = 0; c < ncomp; c++) {
      if ((sflag[c] & 5) == 5) badL = 1;
      if ((sflag[c] & 6) == 6) badR = 1;
    }
    printf("%s %d %d\n", line, !badL, !badR);
  }
  return 0;
}
