#pragma once
#include "trifast.hpp"
#include <bit>
#include <vector>
#include <stdexcept>
using namespace tri;
using T = uint64_t;
struct Data {
    T w;
    bool n;
};
static int weight(T x) { return int(std::popcount(x) + (std::bit_width(x) + 1) / 2); }
static inline T pack(string_view w) {
    T r = 0;
    for (auto i = w.rbegin(); i != w.rend(); i++)
        r = r * 4 + (*i - '0' + 1);
    return r;
}
static string show(T x) {
    string w;
    for (; x; x >>= 2)
        w += '0' + (x & 3) - 1;
    return w;
}
struct Positive {
    int left;
    T q(T x) {
        switch (x & 3) {
        case 0:
            assert(!x);
            --left;
            return 2;
        case 1:
            return (q(x >> 2) << 2) + 2;
        case 2:
            return x + 1;
        default:
            return ((x - 3) << 2) + 6;
        }
    }
    Data h(T x) {
        if (!x || left < 0)
            return {0, false};
        if ((x & 3) == 3)
            return {(q(x >> 2) << 2) + 3, false};
        Data r = h(x >> 2);
        if (!r.w || left < 0)
            return {0, false};
        if ((x & 3) == 1) {
            if (r.n)
                return h((r.w << 2) + 2);
            return {q(q(r.w)), false};
        }
        if (r.n)
            return {(q(r.w) << 2) + 2, false};
        r = h(r.w);
        if (!r.w || left < 0)
            return {0, false};
        if (r.n)
            return {(r.w << 2) + 1, false};
        return {r.w, true};
    }
    T step(T x, int cap) {
        if ((x & 3) == 3 || !x)
            return 0;
        left = cap + 1 - weight(x);
        auto r = h(x >> 2);
        if ((x & 3) == 1) {
            if (!r.n || left < 0)
                return 0;
            r = h(r.w);
        }
        if (r.n || left < 0)
            return 0;
        assert(!r.w || weight(r.w) == cap - left);
        return r.w;
    }
};
