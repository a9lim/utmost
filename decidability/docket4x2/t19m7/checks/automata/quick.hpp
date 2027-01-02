#pragma once
#include "exact.hpp"
#include <cmath>
// A fast way to propose integer certificates. No floating point decision
// rejects a graph. cert() checks every dependence anew using integer rows.
template <int D> struct Quick {
    using LL = int64_t;
    using Row = Exact::Row;
    alignas(64) double v[D + 1][D], x[D];
    double det = 1;
    int basis[D], steps = 0;
    Quick() {
        for (int i = 0; i < D; i++) {
            basis[i] = -1;
            x[i] = 1;
            v[D][i] = 0;
            for (int j = 0; j < D; j++)
                v[i][j] = (i == j);
        }
    }
    template <class RowSource> bool cert(RowSource &rows, int k, const double *c) {
        constexpr LL limit = 10000000000LL;
        if (!(det >= 1 && det <= limit))
            return false;
        LL a[D];
        for (int j = 0; j < D; j++) {
            if (!(c[j] >= -limit && c[j] <= 0) || (c[j] && basis[j] < 0))
                return false;
            a[j] = LL(c[j]);
        }
        LL z[D];
        for (int i = 0; i < D; i++)
            z[i] = LL(det) * rows[k][i];
        for (int j = 0; j < D; j++)
            if (a[j]) {
                auto &r = rows[basis[j]];
                for (int i = 0; i < D; i++)
                    z[i] -= a[j] * r[i];
            }
        for (int i = 0; i < D; i++)
            if (z[i])
                return false;
        return true;
    }
    template <class RowSource> int solve(RowSource &rows, int N) {
        for (int k = 0; k < N;) {
            auto &r = rows[k];
            double score = 0;
#pragma omp simd reduction(+ : score)
            for (int i = 0; i < D; i++)
                score += r[i] * x[i];
            if (score >= det) {
                ++k;
                continue;
            }
            if (++steps > 200)
                return 2;
            alignas(64) double c[D] = {};
            for (int i = 0; i < D; i++)
                if (r[i]) {
                    for (int j = 0; j < D; j++)
                        c[j] += r[i] * v[i][j];
                }
            int t = -1;
            for (int j = 0; j < D; j++)
                if (c[j] && basis[j] < 0) {
                    t = j;
                    break;
                }
            if (t < 0) {
                for (int j = 0; j < D; j++)
                    if (c[j] > 0) {
                        if (t < 0)
                            t = j;
                        else {
                            double q = v[D][j] * c[t] - v[D][t] * c[j];
                            if (q < 0 || (q == 0 && basis[j] < basis[t]))
                                t = j;
                        }
                    }
            }
            if (t < 0)
                return cert(rows, k, c) ? 0 : 2;
            bool reset = basis[t] < 0;
            basis[t] = k;
            double pivot = c[t], sg = pivot < 0 ? -1 : 1;
            if (!(std::abs(pivot) <= 10000000000.))
                return 2;
            double mult = sg / det;
            c[t] -= det;
            for (int i = 0; i <= D; i++) {
                double *a = v[i];
                double at = a[t], sum = 0;
#pragma omp simd reduction(+ : sum)
                for (int j = 0; j < D; j++) {
                    a[j] = std::nearbyint((a[j] * pivot - at * c[j]) * mult);
                    sum += a[j];
                }
                if (i != D)
                    x[i] = sum;
            }
            det = pivot * sg;
            if (reset)
                for (int j = 0; j < D; j++)
                    v[D][j] = basis[j] < 0 ? 0 : det;
            k = 0;
        }
        return 2;
    }
};
