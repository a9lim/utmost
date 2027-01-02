#pragma once
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <array>
namespace tri {
using std::string, std::string_view, std::cout, std::cerr;
static constexpr int limit = 1200;
int width(string_view s) {
    int n = 0;
    for (char c : s)
        n += c == 't' ? 1 : c == '2' ? 3 : 2;
    return n;
}
struct Phase {
    char tag;
    string v;
    int k;
    Phase(char tag = 'H', string v = "", int k = 0) : tag(tag), v(std::move(v)), k(k) {}
    int weight() const { return width(v) + k + (tag == 'N'); }
};
std::ostream &operator<<(std::ostream &o, Phase const &p) {
    return o << p.tag << " " << p.v << " " << p.k;
}
// The pending stack has its active end on the right, and data are reversed.
struct Machine {
    std::array<char, limit> s, x;
    int i, j, k;
    char tag;
    void shift() {
        int a = j - 1;
        while (a >= 0 && x[a] == '0')
            x[a--] = '1';
        if (a < 0) {
            ++k;
            return;
        }
        if (x[a] == '1') {
            x[a] = '2';
            return;
        }
        x[a] = '0';
        x[j++] = '1';
    }
    void marker() {
        while (j > 0 && x[j - 1] != '2')
            s[i++] = x[--j];
        if (j == 0)
            return;
        --j;
        shift();
        x[j++] = '2';
        tag = 'D';
    }
    Phase next() {
        int fuel = 100000;
        while (true) {
            if (--fuel <= 0)
                throw std::runtime_error("fuel");
            if (tag == 'H') {
                marker();
                if (tag == 'H')
                    return Phase(tag, string(s.data(), i), k);
            }
            if (!i) {
                std::reverse(x.begin(), x.begin() + j);
                return Phase(tag, string(x.data(), j), k);
            }
            char a = s[--i];
            if (a == 't') {
                if (tag == 'D')
                    tag = 'N';
                else {
                    tag = 'D';
                    x[j++] = '0';
                }
            } else if (a == '0') {
                if (tag == 'D') {
                    shift();
                    shift();
                } else {
                    tag = 'H';
                    x[j++] = '1';
                }
            } else if (tag == 'D') {
                tag = 'H';
                s[i++] = 't';
            } else {
                tag = 'D';
                shift();
                x[j++] = '1';
            }
        }
    }
    Phase eval(string_view u, string_view stack = "", char t = 'H', int carry = 0) {
        if (2 * (u.size() + stack.size()) + 3 >= limit)
            throw std::runtime_error("too long");
        j = int(u.size());
        i = int(stack.size());
        k = carry;
        tag = t;
        std::copy(stack.begin(), stack.end(), s.begin());
        std::reverse_copy(u.begin(), u.end(), x.begin());
        return next();
    }
    Phase feed(Phase const &p, int d) {
        if (p.tag != 'H')
            throw std::logic_error("requires pending phase");
        int n = p.k + d;
        if (n + 2 * p.v.size() + 5 >= limit)
            throw std::runtime_error("too long");
        if (n == 0) {
            return Phase('H', p.v + '0', 0);
        }
        int r = (n - 1) / 2;
        if (n % 2)
            return Phase('H', p.v + '1' + string(r, '0'), d == 0);
        i = int(p.v.size());
        std::copy(p.v.begin(), p.v.end(), s.begin());
        j = r;
        std::fill(x.begin(), x.begin() + j, '1');
        x[j++] = '2';
        tag = 'D';
        k = 1 + (d == 0);
        return next();
    }
};
struct Orbit {
    int a;
    Phase p;
    Orbit(int a = 1, Phase p = {}) : a(a), p(std::move(p)) {}
    bool hit() const { return p.tag == 'H'; }
};
Orbit resume(Orbit const &r, int d, Machine &m) {
    Phase v = m.feed(r.p, d);
    int j = r.a;
    for (; v.tag == 'D' && !v.v.starts_with("2"); ++j) {
        if (j >= 130)
            throw std::runtime_error("long orbit");
        v = m.eval(v.v, "", 'H', v.k);
    }
    return Orbit(j, std::move(v));
}
Orbit run(string_view w, Machine &m, Orbit r = {}) {
    for (char a : w) {
        if (!r.hit())
            break;
        r = resume(r, a - '0', m);
    }
    return r;
}
} // namespace tri
