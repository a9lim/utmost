// All cycles of the M7 trit map Next below a width bound.
// The first step at a maximum is nonincreasing, so the negative
// interpreter must give data. Enumerate those prefixes incrementally.
// Use a positive interpreter with an exact spill budget thereafter.
#include "lap_eval.hpp"
static T zeros(int a) { return ((T(1) << (2 * a)) - 1) / 3; }
static T pad(int k) { return !k ? 0 : (zeros((k - 1) / 2) << 2) + (k % 2 ? 2 : 3); }
struct Row {
    uint64_t visited = 0, prefix = 0, run = 0, equal = 0, steps = 0, closed = 0, longest = 0;
};
struct Search {
    Machine engine;
    Positive pos;
    std::vector<Row> rows;
    int cap;
    void test(T x, T y, int w) {
        Row &r = rows[w];
        ++r.run;
        assert(weight(x) == w && weight(y) <= w && (y & 3) != 3);
        if (weight(y) == w)
            ++r.equal;
        uint64_t count = 1;
        while (y && y != x && (weight(y) < w || y < x)) {
            y = pos.step(y, w);
            // Any repeated smaller vertex traps the trajectory away
            // from x. Check short walks directly and longer ones with
            // Brent's algorithm.
            ++count;
            if (count == 32 && y && y != x && (weight(y) < w || y < x)) {
                T slow = y;
                uint64_t small = 1, span = 0;
                do {
                    y = pos.step(y, w);
                    ++count;
                    if (y == slow) {
                        y = 0;
                        break;
                    }
                    if (++span == small) {
                        small *= 2;
                        span = 0;
                        slow = y;
                    }
                } while (y && y != x && (weight(y) < w || y < x));
                break;
            }
        }
        r.steps += count;
        r.longest = std::max(r.longest, count);
        if (y == x) {
            cout << "cycle " << w << " " << count;
            for (uint64_t j = 0; j < count; j++) {
                cout << " " << show(y);
                y = pos.step(y, w);
            }
            if (y != x)
                throw std::runtime_error("first step mismatch");
            cout << '\n' << std::flush;
            ++r.closed;
        }
    }
    void tails(T x, int nx, T y, int ny, int k, int w) {
        test(x, y + (pad(k) << ny), w);
        if (w + 2 > cap)
            return;
        for (int d = 0; d < 3; d++) {
            int m = w + 2 + (d == 2);
            if (m > cap)
                break;
            int n = k + d;
            T suffix = n ? pad(n) : 1;
            tails(x + (T(d + 1) << nx), nx + 2, y + (suffix << ny),
                  ny + (n ? ((n + 1) / 2) * 2 : 2), n && d == 0, m);
        }
    }
    void visit(Phase const &p, bool later, T u, int len, int w) {
        ++rows[w].visited;
        if (p.tag != 'H') {
            if (p.v.empty() || p.v[0] == '2')
                return;
            if (p.tag == 'N') {
                if (later)
                    return;
                Phase h = engine.eval(p.v, "", 'H', p.k);
                visit(h, true, u, len, w);
                return;
            }
            ++rows[w].prefix;
            tails(u + (later ? 1 : 2), len * 2 + 2, pack(p.v), p.v.size() * 2, p.k, w);
            return;
        }
        if (w + 2 > cap)
            return;
        for (int d = 0; d < 3; d++) {
            int t = w + 2 + (d == 2);
            if (t > cap)
                break;
            visit(engine.feed(p, d), later, u + (T(d + 1) << (len * 2 + 2)), len + 1, t);
        }
    }
    void search(int m) {
        cap = m;
        rows.resize(m + 1);
        visit(Phase(), false, 0, 0, 2);
        cout << "width visits prefixes tests equal steps longest cycles\n";
        for (int i = 2; i <= m; i++) {
            const auto &r = rows[i];
            cout << i << " " << r.visited << " " << r.prefix << " " << r.run << " " << r.equal
                 << " " << r.steps << " " << r.longest << " " << r.closed << "\n";
        }
    }
};
int main(int argc, char **argv) {
    int w = argc > 1 ? std::stoi(argv[1]) : 29;
    if (w < 5 || w > 55)
        return 2;
    Search a;
    a.search(w);
}
