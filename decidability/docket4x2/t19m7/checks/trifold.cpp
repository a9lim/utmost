// Enumerate the first prefixes where T19's Fold has a result.
// The suffix theorem in TriFold.lean discards every extension there.
#include "trifast.hpp"
#include <iomanip>
#include <vector>

using namespace tri;
struct Stats {
    int64_t nodes = 0, dead = 0, first = 0, second = 0, candidate = 0, loops = 0;
};
struct Search {
    Machine engine;
    std::vector<Stats> rows;
    string x;
    void check(string_view z, bool two, int k, Stats &row) {
        if (width(x) != width(z) + 1 + k)
            throw std::logic_error("width");
        ++(two ? row.second : row.first);
        if (!x.starts_with(z))
            return;
        ++row.candidate;
        string_view t = string_view(x).substr(z.size());
        if (t.empty() || t[0] == '0' || t.find_first_not_of('0', 1) != string_view::npos)
            return;
        ++row.loops;
        cout << (two ? "pair " : "self ") << x << " -> " << z << ' ' << k << '\n';
    }
    void visit(Phase const &p, bool second) {
        auto &row = rows[x.size()];
        ++row.nodes;
        if (p.tag != 'H') {
            if (second) {
                if (p.tag == 'N')
                    check(p.v, true, p.k, row);
                else
                    ++row.dead;
                return;
            }
            if (p.tag != 'D' || p.v[0] == '2') {
                ++row.dead;
                return;
            }
            auto tail = string_view(p.v).substr(1);
            if (p.v[0] == '1') {
                check(tail, false, p.k, row);
                return;
            }
            // H(x)=D(0y). Continue at y with p.k pending carries.
            Phase q = engine.eval(tail, "", 'H', p.k);
            if (q.tag != 'H') {
                if (q.tag == 'N')
                    check(q.v, true, q.k, row);
                else
                    ++row.dead;
                return;
            }
            feed(q, true);
        } else
            feed(p, second);
    }
    void feed(Phase const &p, bool second) {
        if (x.size() + 1 == rows.size())
            return;
        for (int i = 0; i < 3; i++) {
            x.push_back(char('0' + i));
            visit(engine.feed(p, i), second);
            x.pop_back();
        }
    }
};
int main(int argc, char **argv) {
    int n = argc > 1 ? std::stoi(argv[1]) : 17;
    if (n < 1 || n > 25)
        return 2;
    Search a;
    a.rows.resize(n + 1);
    a.visit(Phase(), false);
    cout << "len nodes dead direct paired prefix loops\n";
    int i = 0;
    for (auto &d : a.rows)
        cout << i++ << " " << d.nodes << " " << d.dead << " " << d.first << " " << d.second << " "
             << d.candidate << " " << d.loops << "\n";
}
