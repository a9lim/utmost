#pragma once
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <algorithm>

namespace down_vm {
using U = uint64_t;
struct Phase {
    U x, w;
    int k;
    bool n;
}; // x=0 on an unresolved call
static inline int weight(U x) {
    return 2 * ((std::bit_width(x) + 1) / 2) + std::popcount(x & ~(x << 1) & 0xaaaaaaaaaaaaaaaaULL);
}
static inline std::string show(U v) {
    std::string s;
    for (; v; v >>= 2)
        s += '0' + (v & 3) % 3;
    return s;
}
static constexpr U ones(int n) { return ((U(1) << (2 * n)) - 1) / 3; }
static inline U q(U v, int &k) {
    int a = std::countr_one(v) & ~1;
    U z = v >> a;
    if (!z)
        ++k;
    else if ((z & 3) == 1)
        ++z;
    else
        z = ((z >> 2) << 4) + 13;
    return ((U(1) << a) - 1) / 3 | (z << a);
}
// Execute known data, suspending at an empty call with pending word w.
static Phase run(U x, U w, int k, bool data) {
    for (;;) {
        if (!data) {
            while (x && (x & 3) != 2) {
                w = w * 4 + ((x & 3) == 1);
                x >>= 2;
            }
            if (!x)
                return {0, w, k, false};
            x = q(x >> 2, k) * 4 + 2;
        }
        bool n = false;
        for (;;) {
            if (w == 1)
                return {x, w, k, n};
            if (w & 1) {
                if (n)
                    x = 4 * x + 3;
                n = !n;
            } else if (n) {
                w |= 1;
                break;
            } else
                x = q(x, k);
            w >>= 1;
        }
        data = false;
    }
}
// Continue with one more digit across the suspended carry.
static Phase feed(U w, int k, int digit) {
    int r = k + digit;
    if (!r)
        return {0, w << 2, 0, false};
    if (r & 1)
        return {0, (w * 4 + 1) << (r - 1), digit == 0, false};
    return run(ones(r / 2 - 1) * 4 + 2, w, 1 + (digit == 0), true);
}
} // namespace down_vm
