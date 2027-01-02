// Completely list cycles avoiding zero and odd numbers inside [1,limit].
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using word = uint32_t;
constexpr word visited = 1u << 30, closed = 1u << 31;
constexpr word value = visited - 1;
int main(int argc, char **argv) {
    auto arg = argc > 1 ? std::atoll(argv[1]) : 1 << 20;
    if (arg < 1 || arg > 180000000)
        return 1;
    const word n = word(arg);
    std::vector<word> b(n + 1);
    for (word i = 1; i <= n; ++i) {
        if (i & 1)
            b[i] = 2 * b[i / 2];
        else if (std::countr_zero(i) & 1)
            b[i] = 2 * i - 1;
        else
            b[i] = 2 * b[b[i / 4]];
        assert(b[i] < 2 * i);
    }
    word cycles = 0, deepest = 0, at = 0, max_period = 0;
    for (word i = 4; i <= n; i += 4) {
        if (b[i] & closed)
            continue;
        word j = i, depth = 0;
        while (j && j <= n && !(j & 3) && !(b[j] & ~value)) {
            b[j] |= visited;
            j = b[j] & value;
            ++depth;
        }
        if (depth > deepest) {
            deepest = depth;
            at = i;
        }
        if (j && j <= n && (b[j] & visited)) {
            const word root = j;
            word k = 0;
            std::printf("cycle");
            do {
                std::printf(" %u", j);
                j = b[j] & value;
                ++k;
            } while (j != root);
            std::puts("");
            ++cycles;
            max_period = std::max(max_period, k);
        }
        j = i;
        while (j && j <= n && (b[j] & visited)) {
            b[j] = (b[j] & value) | closed;
            j = b[j] & value;
        }
    }
    std::printf("limit %u, %u positive even cycles, largest period %u\n", n, cycles, max_period);
    std::printf("longest newly marked path %u from %u\n", deepest, at);
}
