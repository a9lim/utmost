// Second search for M7 dependency cycles. Enumerate the data prefix
// under H- and deduce the M7 return by carrying across the boundary.
// The two VMs use the same two-bit packing with trit 0 packed as 3.
#include "lap_vm.hpp"
#include "down_vm.hpp"

namespace {
using lap_vm::Data;
using lap_vm::run;
using lap_vm::U;
using lap_vm::weight;
static U pad(int n) {
    if (n == 0)
        return 0;
    int a = (n - 1) & ~1;
    return (((U(1) << a) - 1) << 2) + (n % 2 ? 1 : 2);
}
struct Row {
    U tests = 0, steps = 0, cycles = 0;
    int longest = 0;
};
struct Search {
    int bound;
    std::array<Row, 64> row{};

    // Follow every possible maximum without breaking ties.
    U follow(U x, int m) {
        if (!x || (x & 3) == 2)
            return 0;
        U u = x >> 2;
        auto z = run(u, 1, 0, m - 1 - weight(u));
        if (!z.x)
            return u;
        if ((x & 3) == 1)
            return z.n ? 0 : z.x;
        if (!z.n || weight(z.x) + 2 > m)
            return 0;
        return z.x * 4 + 1;
    }
    void test(U u, int w, Data z) {
        if (!z.x || (z.x & 3) == 2)
            return;
        int m = w + 1 + z.d + z.n;
        if (m < w + 2 || m > bound)
            return;
        U p = u * 4 + (z.n ? 3 : 1);
        U x = z.n ? z.x * 4 + 1 : z.x;
        assert(weight(p) == w + 2 && weight(x) == m && follow(p, m) == x);
        auto &r = row[m];
        ++r.tests;
        int j = 1;
        U saved = 0;
        U y = x;
        while (y && y != p) {
            if (saved == y) {
                y = 0;
                break;
            }
            if ((j & (j - 1)) == 0)
                saved = y;
            if (j > 100000)
                std::abort();
            y = follow(y, m);
            ++j;
        }
        r.steps += j;
        r.longest = std::max(r.longest, j);
        if (y == p) {
            ++r.cycles;
            std::cout << "cycle " << m << " " << j;
            for (int i = 0; i < j; ++i) {
                std::cout << ' ' << lap_vm::show(y);
                y = follow(y, m);
            }
            if (y != p)
                std::abort();
            std::cout << '\n' << std::flush;
        }
    }
    // A data return of H- on the short prefix. For a D return the
    // suffix has to consist solely of zeros to grow enough.
    void extensions(U u, int i, int w, U a, int j, bool n, int k) {
        test(u, w, {a + (pad(k) << j), n, k != 0});
        if (w + 4 > bound)
            return;
        for (int d = 0; d <= (n ? 2 : 0); ++d) {
            int m = w + 2 + (d == 2);
            if (m + 2 > bound)
                break;
            int r = k + d;
            U y = r ? pad(r) : 3;
            extensions(u + (U(d ? d : 3) << i), i + 2, m, a + (y << j),
                       j + (r ? ((r + 1) & ~1) : 2), n, d == 0 && r);
        }
    }
    void enumerate(U u, int i, int w, down_vm::Phase v) {
        if (v.x) {
            if ((v.x & 3) != 2)
                extensions(u, i, w, v.x, (std::bit_width(v.x) + 1) & ~1, v.n, v.k);
            return;
        }
        // M7 resumes the H- suspension with pad(k). Odd k hits.
        // On even positive k the first spill has already occurred.
        if (v.k && !(v.k & 1) && w + 3 <= bound)
            test(u, w, run(pad(v.k), v.w, 1, bound - 1 - w));
        if (w + 4 > bound)
            return;
        for (int d = 0; d < 3; ++d) {
            int m = w + 2 + (d == 2);
            if (m + 2 <= bound)
                enumerate(u + (U(d ? d : 3) << i), i + 2, m, down_vm::feed(v.w, v.k, d));
        }
    }
    void all(int n) {
        bound = n;
        enumerate(0, 0, 0, {0, 1, 0, false});
        std::cout << "width tests steps longest cycles\n";
        for (int i = 2; i <= n; ++i) {
            auto &r = row[i];
            std::cout << i << " " << r.tests << " " << r.steps << " " << r.longest << " "
                      << r.cycles << "\n";
        }
    }
};
} // namespace
int main(int argc, char **argv) {
    int m = argc == 2 ? std::atoi(argv[1]) : 29;
    if (m < 5 || m > 55)
        return 2;
    Search s;
    s.all(m);
}
