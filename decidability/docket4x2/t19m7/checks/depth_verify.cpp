// Independent depth census, using the recursive H (different trit encoding).
#define DEPTH_VERIFY
#include "downverify.cpp"

static int width(T x) {
    return 2 * ((std::bit_width(x) + 1) / 2) + std::popcount(x & (x >> 1) & 0x5555555555555555ULL);
}

static int needed(T x) {
    // All prefixes with an answer have the same tag. Their lengths
    // are a final interval, so use binary search for its first point.
    int n = (std::bit_width(x) + 1) / 2, l = 0;
    while (l + 1 < n) {
        int m = (l + n) / 2;
        if (h(x % (T(1) << (2 * m))).w)
            n = m;
        else
            l = m;
    }
    return width(x % (T(1) << (2 * n)));
}

struct Best {
    T count = 0, hit = 0, w = 0, a = 0;
    int least = 100, accepted = 100;
    void update(T x, int d, bool ok) {
        ++count;
        if (d < least || (d == least && width(x) < width(w)))
            least = d, w = x;
        if (ok) {
            ++hit;
            if (d < accepted || (d == accepted && width(x) < width(a)))
                accepted = d, a = x;
        }
    }
};

static Best depth[64];

static void visit(T x, int tail, int size, int bound, int prior) {
    T u = x;
    int k = 0;
    bool ok;
    for (;;) {
        if (size + k > 61)
            std::abort();
        auto a = h(u);
        ok = !a.w;
        if (ok || a.exit || (a.w & 3) == 3)
            break;
        u = a.w;
        ++k;
    }
    if (k < prior)
        std::abort();
    if (k > prior) {
        u = x;
        int d = 0;
        for (int i = 1; i <= k; i++) {
            d = std::max(d, needed(u));
            if (i > prior)
                depth[i].update(x, d, ok);
            u = h(u).w;
        }
    }
    if (!ok || size + 2 > bound)
        return;
    visit(x + (T(1) << tail), tail + 2, size + 2, bound, k);
    visit(x + (T(2) << tail), tail + 2, size + 2, bound, k);
    if (size + 3 <= bound)
        visit(x + (T(3) << tail), tail + 2, size + 3, bound, k);
}

int main(int argc, char **argv) {
    int bound = argc == 2 ? std::atoi(argv[1]) : 29;
    if (bound < 3 || bound > 59)
        return 2;
    visit(0, 0, 0, bound, 0);
    std::cout << "n minimal_prefixes of_which_hit depth example hit_depth hit_example\n";
    for (int i = 1; depth[i].count; ++i) {
        auto r = depth[i];
        std::cout << i << " " << r.count << " " << r.hit << " " << r.least << " " << digits(r.w)
                  << " " << r.accepted << " " << (r.a ? digits(r.a) : "-") << "\n";
    }
    return 0;
}
