#pragma once
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
#include <array>

namespace lap_vm {
using U = uint64_t;
struct Data {
    U x;
    bool n;
    int d;
};
static int weight(U v) {
    return 2 * ((std::bit_width(v) + 1) / 2) + std::popcount(v & ~(v << 1) & 0xaaaaaaaaaaaaaaaaULL);
}
static std::string show(U v) {
    std::string s;
    for (; v; v >>= 2)
        s += '0' + (v & 3) % 3;
    return s;
}
static U q(U v, int &d) {
    U y = 0;
    int k = 0;
    while ((v & 3) == 3) {
        y |= U(1) << k;
        k += 2;
        v >>= 2;
    }
    if (!v) {
        ++d;
        v = 1;
    } else if ((v & 3) == 1)
        ++v;
    else
        v = ((v >> 2) << 4) + 13;
    return y | (v << k);
}
// State H when entering the outer loop, D or N in the inner loop.
// The low bit executes first and the final sentinel is 1.
static Data run(U x, U w, int d, int bound) {
    while (x && d <= bound) {
        while (x && (x & 3) != 2) {
            w = (w << 2) + ((x & 3) == 1);
            x >>= 2;
        }
        if (!x)
            break;
        x = q(x >> 2, d) * 4 + 2;
        bool n = false;
        while (d <= bound) {
            if (w == 1)
                return {x, n, d};
            if (w & 1) {
                if (n)
                    x = 4 * x + 3;
                n = !n;
            } else if (n) {
                w |= 1;
                break;
            } else
                x = q(x, d);
            w >>= 1;
        }
    }
    return {0, false, 0};
}
} // namespace lap_vm
