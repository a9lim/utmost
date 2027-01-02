// Independent check of downsteps, using the recursive H equations.
// Cache all short recursive answers. Test cycle maxima by following
// their actual orbits in the interval, without the tie break of downsteps.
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
static int width(T x) { return std::popcount(x) + int((std::bit_width(x) + 1) / 2); }
static std::string digits(T x) {
    std::string s;
    for (; x; x >>= 2)
        s += char('0' + (x & 3) - 1);
    return s;
}

#include <cassert>
#include <array>
struct Count {
    T prefixes = 0, viable = 0, tested = 0, flat = 0, steps = 0, longest = 0, loops = 0;
};
static std::array<Count, 64> row;
static void test(T x, int m) {
    auto &r = row[m];
    ++r.tested;
    T v = x, j = 0, old = 0;
    do {
        if (old == v)
            break;
        if (!j || std::has_single_bit(j))
            old = v;
        if (++j > 1000000)
            std::abort();
        auto a = h(v);
        if (!a.w || a.exit) {
            assert(j > 1);
            break;
        }
        v = a.w;
        int n = width(v);
        if (j == 1) {
            assert(n <= m);
            r.flat += n == m;
        }
        if (v == x) {
            ++r.loops;
            std::cout << "cycle " << m << " " << j << " " << digits(x) << '\n' << std::flush;
            break;
        }
        if (n > m || (v & 3) == 3)
            break;
    } while (true);
    r.steps += j;
    r.longest = std::max(r.longest, j);
}
static void search(T x, int tail, int size, int bound) {
    auto a = h(x);
    if (!a.w) {
        ++row[size].prefixes;
        if (size + 2 > bound)
            return;
        search(x + (T(1) << tail), tail + 2, size + 2, bound);
        search(x + (T(2) << tail), tail + 2, size + 2, bound);
        if (size + 3 <= bound)
            search(x + (T(3) << tail), tail + 2, size + 3, bound);
    } else if (!a.exit && ((a.w & 3) != 3 || x == 3)) {
        ++row[size].viable;
        assert(width(a.w) <= size);
        test(x, size);
        if (x == 3)
            return;
        while (size + 2 <= bound) {
            x += (T(1) << tail);
            tail += 2;
            size += 2;
            test(x, size);
        }
    }
}
int main(int argc, char **argv) {
    int bound = argc == 2 ? std::atoi(argv[1]) : 29;
    if (bound < 3 || bound > 59)
        return 2;
    search(0, 0, 0, bound);
    std::cout << "width suspended viable tested flat steps longest cycles\n";
    for (int i = 0; i <= bound; i++) {
        auto r = row[i];
        std::cout << i << " " << r.prefixes << " " << r.viable << " " << r.tested << " " << r.flat
                  << " " << r.steps << " " << r.longest << " " << r.loops << '\n';
    }
}
