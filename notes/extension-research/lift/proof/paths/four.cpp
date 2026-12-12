// Integer bounds for a weighted sum over every full path in a four-letter cube.
// The Python checker provides the positive factors and checks the resulting inequalities.
#include <algorithm>
#include <array>
#include <cassert>
#include "dyadic.h"
#include <type_traits>
#include <iostream>
#include <vector>

using namespace std;
using Word = array<int, 4>;

vector<Word> types(int q) {
    vector<Word> out;
    for (int a = q; a >= 0; --a)
        for (int b = q - a; b >= 0; --b)
            for (int c = q - a - b; c >= 0; --c)
                out.push_back({a, b, c, q - a - b - c});
    return out;
}

int rank_of(Word t) { return t[1] + 2 * t[2] + 3 * t[3]; }

int index_of(Word t) {
    int i = t[1] + t[2] + t[3], j = t[2] + t[3];
    return i * (i + 1) * (i + 2) / 6 + j * (j + 1) / 2 + t[3];
}

Word combine(Word t, Word z) {
    for (int i = 0; i < 4; ++i)
        t[i] += z[i];
    return t;
}

struct Arc {
    int head, step;
    Dyadic weight;
};
struct Cell {
    array<Arc, 3> arcs;
    int degree = 0;
};

int main() {
    ios::sync_with_stdio(false);
    int n, k;
    cin >> n >> k;
    assert(2 <= k && k <= n && n <= 200);
    const int m = 3 * k + 1, c = 3 * n / 2;
    auto active = types(k), all = types(n);
    int N = active.size();
    vector<Cell> graph(N);
    vector<Dyadic> factor(all.size()), lower(all.size()), upper(all.size());
    vector<array<Dyadic, 4>> edge(all.size());

    auto read = []() {
        Dyadic a;
        cin >> a.v >> a.e;
        assert(cin && 0 < a.v && a.v <= (U(1) << 60) && -1000 <= a.e && a.e <= 1000);
        return a;
    };

    for (auto &a : factor)
        a = read();
    for (int i = 0; i < N; ++i) {
        auto &v = graph[i];
        for (int j = 0; j < 3; ++j)
            if (active[i][j]) {
                Word t = active[i];
                --t[j];
                ++t[j + 1];
                int head = index_of(t);
                assert(head > i && active[head] == t);
                v.arcs[v.degree++] = {head, j, read()};
            }
    }
    vector<int> id(N);
    vector<Dyadic> f(N), b(N);
    for (auto z : types(n - k)) {
        Dyadic initial = read();
        for (int i = 0; i < N; ++i)
            id[i] = index_of(combine(active[i], z));

        // Prefix includes the current vertex. Suffix excludes it.
        auto pass = [&](auto flag) {
            constexpr bool up = decltype(flag)::value;
            fill(f.begin(), f.end(), Dyadic{});
            f[0] = initial;
            for (int i = 0; i < N; ++i) {
                f[i] = mul<up>(f[i], factor[id[i]]);
                const auto &v = graph[i];
                for (int j = 0; j < v.degree; ++j) {
                    const auto &a = v.arcs[j];
                    f[a.head] = add<up>(f[a.head], mul<up>(f[i], a.weight));
                }
            }
            int pivot = (c - rank_of(z)) % m;
            if (pivot < 0)
                pivot += m;
            for (int i = N - 1; i >= 0; --i) {
                const auto &v = graph[i];
                Dyadic w = (i == N - 1 ? Dyadic{1, 0} : Dyadic{});
                for (int j = 0; j < v.degree; ++j) {
                    const auto &a = v.arcs[j];
                    Dyadic t = mul<up>(a.weight, b[a.head]);
                    w = add<up>(w, t);
                    if (up && n % 2 && rank_of(active[i]) == pivot) {
                        auto &q = edge[id[i]][a.step];
                        q = add<true>(q, mul<true>(f[i], t));
                    }
                }
                b[i] = mul<up>(w, factor[id[i]]);
                if (!up) {
                    auto &q = lower[id[i]];
                    q = add<false>(q, mul<false>(f[i], w));
                } else if (!(n % 2) && rank_of(active[i]) == pivot) {
                    auto &q = upper[id[i]];
                    q = add<true>(q, mul<true>(f[i], w));
                }
            }
            if (up && n % 2 && pivot == m - 1) {
                auto &q = edge[id[N - 1]][3];
                q = add<true>(q, f[N - 1]);
            }
        };
        pass(false_type{});
        pass(true_type{});
    }
    for (auto t : all) {
        int i = index_of(t);
        auto emit = [](Dyadic a) { cout << a.v << ' ' << a.e << ' '; };
        emit(lower[i]);
        if ((rank_of(t) - c) % m == 0) {
            if (n % 2)
                for (auto a : edge[i])
                    emit(a);
            else
                emit(upper[i]);
        }
        cout << '\n';
    }
}
