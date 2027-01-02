// Independent check of trifold.cpp. Two low bits per trit, 1..3 for 0..2.
// Evaluate H- afresh on every visited word. No carry count or pending stack.
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using T = __uint128_t;
struct Data {
    T bits;
    bool n;
};
static T jump(T x) {
    if (!x)
        return 0;
    switch (x & 3) {
    case 1:
        return (jump(x >> 2) << 2) + 2;
    case 2:
        return x + 1;
    case 3:
        return ((x >> 2) << 4) + 6;
    default:
        std::abort();
    }
}
static Data h(T x) {
    if (!x)
        return {0, false};
    if ((x & 3) == 3)
        return {(jump(x >> 2) << 2) + 3, false};
    auto p = h(x >> 2);
    if (!p.bits)
        return p;
    if ((x & 3) == 1) {
        if (p.n)
            return h((p.bits << 2) + 2);
        return {jump(jump(p.bits)), false};
    }
    assert((x & 3) == 2);
    if (p.n)
        return {(jump(p.bits) << 2) + 2, false};
    auto t = h(p.bits);
    if (!t.bits)
        return t;
    if (t.n)
        return {(t.bits << 2) + 1, false};
    return {t.bits, true};
}
static int width(T x) {
    int w = 0;
    for (; x; x >>= 2)
        w += (x & 3) == 3 ? 3 : 2;
    return w;
}
static std::string trits(T x) {
    std::string s;
    for (; x; x >>= 2)
        s += '0' + int(x & 3) - 1;
    return s;
}
struct Row {
    uint64_t nodes = 0, dead = 0, one = 0, two = 0, matched = 0, closed = 0;
    void finish(T x, T z, bool pair) {
        ++(pair ? two : one);
        assert(width(x) > width(z));
        T a = x;
        for (T b = z; b; b >>= 2) {
            if ((b & 3) != (a & 3))
                return;
            a >>= 2;
        }
        ++matched;
        if ((a & 3) < 2)
            return;
        for (a >>= 2; a; a >>= 2)
            if ((a & 3) != 1)
                return;
        ++closed;
        std::cout << (pair ? "pair " : "self ") << trits(x) << " -> " << trits(z) << " "
                  << width(x) - width(z) - 1 << "\n";
    }
};
static std::vector<Row> rows;
static void check(T x, size_t len) {
    auto &r = rows[len];
    ++r.nodes;
    auto d = h(x);
    if (d.bits) {
        if (d.n || (d.bits & 3) == 3) {
            ++r.dead;
            return;
        }
        if ((d.bits & 3) == 2) {
            r.finish(x, d.bits >> 2, false);
            return;
        }
        auto t = h(d.bits >> 2);
        if (t.bits) {
            if (t.n)
                r.finish(x, t.bits, true);
            else
                ++r.dead;
            return;
        }
    }
    if (len + 1 == rows.size())
        return;
    for (T c = 1; c <= 3; ++c)
        check(x + (c << (2 * len)), len + 1);
}
int main(int argc, char **argv) {
    int depth = argc > 1 ? std::atoi(argv[1]) : 16;
    if (depth < 1 || depth > 25)
        return 2;
    // The width bound gives at most 3*depth+1 units in any intermediate
    // word, hence at most 38 trits. Every value fits in the 128-bit type.
    rows.resize(depth + 1);
    check(0, 0);
    std::cout << "len nodes dead direct paired prefix loops\n";
    int i = 0;
    for (auto r : rows)
        std::cout << i++ << " " << r.nodes << " " << r.dead << " " << r.one << " " << r.two << " "
                  << r.matched << " " << r.closed << "\n";
}
