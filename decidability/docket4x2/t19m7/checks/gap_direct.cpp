// Independent check of gap_seeds.cpp using only B on unsigned inputs.
// Run one width at a time. A(s) in the two seed moves is recovered
// by reflecting at the exact power of two needed for that branch.
#include <bit>
#include <cstdint>
#include <array>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
using N = __uint128_t;
using U = uint64_t;
struct Totals {
    uint64_t tests = 0, steps = 0, depth = 0, from = 0, hits = 0;
    std::array<uint64_t, 32> by{};
    void emit(int m) const {
        std::cout << m << " " << tests << " " << steps << " " << depth << " " << from << " "
                  << hits;
        for (int i = 0; i < 32; ++i)
            if (by[i])
                std::cout << " " << i << "/" << by[i];
        std::cout << "\n";
    }
    void add(U start, U t, int j = -1) {
        if (t > depth) {
            depth = t;
            from = start;
        }
        ++tests;
        steps += t;
        if (j >= 0) {
            ++hits;
            ++by.at(j);
        }
    }
};
static int zeros(U n) { return std::countr_zero(n); }
static int zeros(N n) { return U(n) ? zeros(U(n)) : 64 + zeros(U(n >> 64)); }
template <class T> T B(T n) {
    if (!n)
        return 0;
    if (n & 1)
        return B(n / 2) << 1;
    if (zeros(n) % 2 == 1)
        return 2 * n - 1;
    return B(B(n / 4)) << 1;
}
struct Checker {
    int width;
    U limit;
    Totals full;
    std::array<Totals, 64> row;
    std::array<U, 64> count{};
    int hit(U low, int m) {
        // root(j)+1092 is 11 binary shifted 12+2j places.
        U r = low + 1092;
        int k = zeros(r);
        if (k < 12 || k + 2 > m || k % 2 != 0)
            return -1;
        U mask = (U(1) << (k + 2)) - 1;
        if ((low & mask) != (U(3) << k) - 1092)
            return -1;
        return (k - 12) / 2;
    }
    void mod(U seed, int m) {
        U size = U(1) << m;
        U n = size - seed;
        for (U t = 0; t < 10000; ++t) {
            if (!n || n % 4 || zeros(n) % 2)
                return row[m].add(seed, t);
            int i = hit(n, m);
            if (i >= 0)
                return row[m].add(seed, t, i);
            n = B(n) % size;
        }
        throw std::runtime_error("mod cycle");
    }
    void large(U seed) {
        N n = 2 * limit - seed;
        for (U t = 0; t + width <= 124; ++t) {
            if (!n || n % 4 || zeros(n) % 2)
                return full.add(seed, t);
            int i = hit(U(n) % limit, width);
            if (i >= 0)
                return full.add(seed, t, i);
            N b = n <= UINT64_MAX / 2 ? B(U(n)) : B(n);
            if (2 * n - b >= limit)
                return full.add(seed, t + 1);
            n = b;
        }
        throw std::runtime_error("large budget");
    }
    // Visit all doubling runs. Do the 2*A move once per new value.
    void visit(U first) {
        for (U s = first; s < limit; s *= 2) {
            int k = std::bit_width(s);
            count[k]++;
            large(s);
            for (int j = k; j <= width; ++j)
                mod(s, j);
            if (s < limit / 4) {
                U x = B(limit / 4 - s);
                if (x)
                    visit(limit - 2 * x);
            }
        }
    }
    void all(int n) {
        width = n;
        limit = U(1) << width;
        visit(1);
        std::cout << "bits seeds\n";
        for (int k = 1; k <= n; ++k)
            std::cout << k << " " << count[k] << "\n";
        std::cout << "clip tests steps depth seed rays by_index\n";
        for (int k = 1; k <= n; ++k)
            row[k].emit(k);
        std::cout << "gap tests steps depth seed rays by_index\n";
        full.emit(n);
    }
};
int main(int argc, char **argv) {
    int n = (argc > 1) ? std::atoi(argv[1]) : 23;
    if (n < 2 || n > 55)
        return 2;
    Checker s;
    s.all(n);
}
