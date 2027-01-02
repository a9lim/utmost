// Classify both the clipped M7 map and the M7 orbits of bounded gap.
// Use only the T19 recursion, saturated at a chosen positive gap.
// Stack storage follows the bit limit. Abort on any unresolved orbit.
#include <bit>
#include <cassert>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
using U = uint64_t;
using Wide = __uint128_t;
template <class T> int v2(T n) {
    U low = static_cast<U>(n);
    if constexpr (sizeof(T) > sizeof(U)) {
        if (!low)
            return 64 + std::countr_zero(U(n >> 64));
    }
    return std::countr_zero(low);
}
// If A(a)−2a is strictly below b, return that gap. All other
// results give zero, including any non-terminating A evaluation.
template <class T> U gap(T a, U b) {
    if (a <= 1 || b <= 1)
        return 0;
    if (a & 1) {
        if (b <= 4)
            return 0;
        U r = gap((a >> 1) + 1, (b - 1) / 2);
        return r ? 2 * r + 2 : 0;
    }
    if (v2(a) & 1)
        return 1;
    U x = gap(a >> 2, (b + 3) / 4);
    if (!x)
        return 0;
    U y = gap((a >> 1) + x, (b - 4 * x + 1) / 2);
    return y ? 4 * x + 2 * y : 0;
}
// r_j = 3*2^(12+2j)-1092, so the reflected ray has
// a-1092 = 2^(12+2j) * (4h+1) for h nonnegative.
template <class T> int ray(T a, int bits) {
    if (a <= 1092)
        return -1;
    T x = a - 1092;
    int v = v2(x);
    if (v < 12 || v + 2 > bits || v % 2 || ((x >> v) & 3) != 1)
        return -1;
    return (v - 12) / 2;
}
struct Record {
    U tests = 0, steps = 0, roots = 0;
    int depth = 0;
    U from = 0;
    std::array<U, 32> byRoot{};
    void done(int j, U s, int t = -1) {
        ++tests;
        steps += j;
        if (j > depth) {
            depth = j;
            from = s;
        }
        if (t >= 0) {
            ++roots;
            ++byRoot.at(t);
        }
    }
    void write(int k) const {
        std::cout << k << " " << tests << " " << steps << " " << depth << " " << from << " "
                  << roots;
        for (int i = 0; i < 32; ++i)
            if (byRoot[i])
                std::cout << " " << i << "/" << byRoot[i];
        std::cout << "\n";
    }
};
struct Search {
    int bits;
    U top;
    bool regular, large;
    std::array<Record, 64> clipped{};
    Record high{};
    std::array<U, 64> seeds{};
    void finite(U s, int m) {
        U a = s, d = U(1) << m;
        auto &row = clipped[m];
        for (int j = 0; j <= 10000; ++j) {
            if (!a || (a & 3) || (v2(a) & 1))
                return row.done(j, s);
            int t = ray(a, m);
            if (t >= 0)
                return row.done(j, s, t);
            U g = gap(a, 2 * (d - a));
            if (!g)
                return row.done(j + 1, s);
            a = (2 * a + g) & (d - 1);
        }
        std::cerr << "unresolved clipped " << s << " " << m << "\n";
        throw std::runtime_error("budget");
    }
    void infinite(U s) {
        Wide a = s;
        for (int j = 0; bits + j <= 123; ++j) {
            if ((a & 3) || (v2(a) & 1))
                return high.done(j, s);
            int t = ray(a, bits);
            if (t >= 0)
                return high.done(j, s, t);
            U g = a <= UINT64_MAX ? gap(U(a), top) : gap(a, top);
            if (!g)
                return high.done(j + 1, s);
            a = 2 * a + g;
        }
        std::cerr << "unresolved large " << s << " " << bits << "\n";
        throw std::runtime_error("budget");
    }
    void tree(U s) {
        int m = std::bit_width(s);
        ++seeds[m];
        if (large)
            infinite(s);
        if (regular)
            for (int j = m; j <= bits; ++j)
                finite(s, j);
        if (2 * s >= top)
            return;
        tree(2 * s);
        if (4 * s >= top)
            return;
        U g = gap(s, top / 2 - 2 * s);
        if (g)
            tree(4 * s + 2 * g);
    }
    void all(int n, bool small, bool big) {
        bits = n;
        top = U(1) << bits;
        regular = small;
        large = big;
        tree(1);
        std::cout << "bits seeds\n";
        for (int k = 1; k <= n; ++k)
            std::cout << k << " " << seeds[k] << "\n";
        if (small) {
            std::cout << "clip tests steps depth seed rays by_index\n";
            for (int k = 1; k <= n; ++k)
                clipped[k].write(k);
        }
        if (big) {
            std::cout << "gap tests steps depth seed rays by_index\n";
            high.write(n);
        }
    }
};
int main(int argc, char **argv) {
    int bits = argc > 1 ? std::atoi(argv[1]) : 23;
    int mode = argc > 2 ? std::atoi(argv[2]) : 3;
    if (bits < 2 || bits > 55 || mode < 1 || mode > 3)
        return 1;
    Search s;
    s.all(bits, mode & 1, mode & 2);
}
