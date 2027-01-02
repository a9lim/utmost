// Independent bottom-up scan of the nonnegative rational map.
// The search bounds the numerator of every phase, with no period cutoff.
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using U = uint32_t;
int main() {
    constexpr U N = 1u << 20;
    std::vector<U> r(N + 1), seen(N + 1);
    U whole = 0, six = 0, nodes = 0;
    for (U b = 1; b <= 127; b += 2) {
        for (U x = 1; x <= N; ++x) {
            if (x % 2)
                r[x] = x <= b ? 0 : 2 * r[(x - b) / 2];
            else if (std::countr_zero(x) % 2)
                r[x] = x * 2 <= b ? 0 : 2 * x - b;
            else
                r[x] = 2 * r[r[x / 4]];
            assert(r[x] < 2 * x);
            seen[x] = 0;
        }
        for (U i = 1; i <= N; ++i) {
            U x = i;
            while (x && x <= N && !seen[x]) {
                seen[x] = i;
                ++nodes;
                x = r[x];
            }
            if (!x || x > N || seen[x] != i)
                continue;
            const U start = x;
            U q = 0;
            do {
                ++q;
                x = r[x];
            } while (x != start);
            const U g = std::gcd(start, b);
            if (g == 1) {
                std::cout << "reduced cycle " << q << " at denominator " << b << " numerators";
                do {
                    std::cout << ' ' << x;
                    x = r[x];
                } while (x != start);
                std::cout << '\n';
            }
            if (q == 1 && g == b)
                ++whole;
            else if (q == 6 && 63 * g == b)
                ++six;
            else
                return 1;
        }
    }
    std::cout << "checked " << nodes << " nodes, " << whole << " positive fixed points and " << six
              << " six-cycles including rescalings\n";
}
