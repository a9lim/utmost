// Independent check of downall, using the recursive H equations.
// Follow every input by the direct recursion. A negative answer
// (exit or a leading 2) is inherited on all extensions. The prefix
// enumeration only extends inputs which reach hit.
// The left trit is in the two least significant bits. 1, 2, 3 represent 0, 1, 2.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <algorithm>
#include <bit>
using T = uint64_t;
struct Answer {
    T w;
    bool exit;
};
static T q(T x) {
    if ((x & 3) == 2)
        return x + 1;
    if ((x & 3) == 3)
        return ((x - 3) << 2) + 6;
    if (!x)
        return 0;
    return (q(x >> 2) << 2) + 2;
}
static constexpr int limit = 1 << 18;
static T table[limit];
static inline Answer h(T x);
static Answer direct(T x) {
    if (!x)
        return {0, false};
    if ((x & 3) == 3)
        return {3 + (q(x >> 2) << 2), false};
    Answer a = h(x >> 2);
    if (!a.w)
        return a;
    if ((x & 3) == 1) {
        if (!a.exit)
            return {q(q(a.w)), false};
        return h((a.w << 2) + 2);
    }
    if (a.exit)
        return {(q(a.w) << 2) + 2, false};
    a = h(a.w);
    if (!a.w)
        return a;
    if (a.exit)
        return {(a.w << 2) + 1, false};
    return {a.w, true};
}
static inline Answer h(T x) {
    if (x >= limit)
        return direct(x);
    auto a = table[x];
    if (!a) {
        auto z = direct(x);
        a = 4 * z.w + 2 + z.exit;
        table[x] = a;
    }
    return {a >> 2, bool(a & 1)};
}
static std::string digits(T x) {
    std::string s;
    for (; x; x >>= 2)
        s += char('0' + (x & 3) - 1);
    return s;
}

#include <cassert>
#include <array>

#ifndef DEPTH_VERIFY
struct Count {
    T hit = 0, stop = 0, trap = 0, witness = 0;
    int longest = -1;
};
static std::array<Count, 64> row;
static void search(T x, int tail, int size, int bound) {
    auto &r = row[size];
    T u = x;
    for (int k = 0;; ++k) {
        if (k > r.longest) {
            r.longest = k;
            r.witness = x;
        }
        if (size + k > 61)
            std::abort();
        auto a = h(u);
        if (!a.w)
            break;
        if (a.exit) {
            ++r.stop;
            return;
        }
        if ((a.w & 3) == 3) {
            ++r.trap;
            return;
        }
        u = a.w;
    }
    ++r.hit;
    if (size + 2 > bound)
        return;
    search(x + (T(1) << tail), tail + 2, size + 2, bound);
    search(x + (T(2) << tail), tail + 2, size + 2, bound);
    if (size + 3 <= bound)
        search(x + (T(3) << tail), tail + 2, size + 3, bound);
}
int main(int argc, char **argv) {
    int bound = argc == 2 ? std::atoi(argv[1]) : 29;
    if (bound < 3 || bound > 59)
        return 2;
    search(0, 0, 0, bound);
    std::cout << "width hit N_roots trap_roots max_D witness\n";
    for (int i = 0; i <= bound; i++) {
        auto r = row[i];
        std::cout << i << " " << r.hit << " " << r.stop << " " << r.trap << " " << r.longest << " "
                  << digits(r.witness) << '\n';
    }
}
#endif
