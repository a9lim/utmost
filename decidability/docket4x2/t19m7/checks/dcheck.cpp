// Verify the first N positive integers for the equation A(n)=4n.
// The computed entry is zero if no answer at most 4n exists.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <bit>
#include <algorithm>
#include <cassert>
using namespace std;
int main(int argc, char **argv) {
    uint64_t limit = (argc > 1) ? atoll(argv[1]) : 1000000;
    assert(limit > 0 && limit < 190000000);
    vector<uint32_t> V(limit + 1);
    uint64_t solved = 0, equal = 0, best = ~0ULL, winner = 0;
    uint64_t hist[36] = {};
    for (uint64_t n = 1; n <= limit; n++) {
        uint64_t t = 0;
        if (n & 1) {
            if (n != 1)
                t = 2ull * V[(n + 1) / 2];
        } else if (countr_zero(n) & 1)
            t = 2 * n + 1;
        else {
            uint64_t m = V[n / 4];
            if (m > 0 && m < n)
                t = 2ull * V[m];
        }
        if (!t || t > 4 * n)
            continue;
        ++solved;
        V[n] = t;
        if (t == 4 * n) {
            ++equal;
            printf("equal %llu\n", (unsigned long long)n);
        } else if (n % 4 == 0 && !(countr_zero(n) & 1)) {
            ++hist[countr_zero(4 * n - t)];
            if (best > 4 * n - t) {
                best = 4 * n - t;
                winner = n;
            }
        }
    }
    printf("limit %llu, answers <=4n %llu, equal %llu, closest from below (even guard and multiple "
           "of 4) %llu gap %llu\n",
           (unsigned long long)limit, (unsigned long long)solved, (unsigned long long)equal,
           (unsigned long long)winner, (unsigned long long)best);
    for (int i = 1; i < 34; i++)
        if (hist[i])
            printf("v2=%d  count=%llu\n", i, (unsigned long long)hist[i]);
}
