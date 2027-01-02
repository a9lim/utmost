// Independent prefix enumeration from the recursive equations, no continuation stack.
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
static Answer h(T x) {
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
static int width(T x) { return std::popcount(x) + int((std::bit_width(x) + 1) / 2); }
static std::string digits(T x) {
    std::string s;
    for (; x; x >>= 2)
        s += char('0' + (x & 3) - 1);
    return s;
}
static uint64_t live = 0, total = 0;
static void check(T w, int i, int depth) {
    ++total;
    auto a = h(w);
    if (a.w) {
        if (!a.exit && (a.w & 3) != 3) {
            ++live;
            std::cout << digits(w) << " " << digits(a.w) << " " << width(w) + 1 - width(a.w)
                      << "\n";
        }
        return;
    }
    if (i == depth)
        return;
    for (T c = 1; c <= 3; c++)
        check(w + (c << (2 * i)), i + 1, depth);
}
int main(int argc, char **argv) {
    int depth = argc > 1 ? std::atoi(argv[1]) : 18;
    if (depth < 1 || depth > 20)
        return 2;
    std::ios::sync_with_stdio(false);
    check(0, 0, depth);
    std::cerr << total << " prefixes inspected, " << live << " continuing\n";
}
