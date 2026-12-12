#pragma once
#include "dyadic.h"
#include <array>
#include <functional>
#include <iostream>
#include <numeric>
#include <type_traits>
#include <vector>

using namespace std;
static_assert(d == 23 || d == 24 || d == 26 || d == 28);
constexpr int half = (d + 1) / 2;
using Type = array<int, 7>;
using Triple = array<int, 3>;

constexpr Dyadic one{1, 0};

template <size_t n> int rank_of(const array<int, n> &x) {
    return accumulate(x.begin(), x.end(), 0);
}

template <size_t n> array<int, n> flip(array<int, n> x) {
    reverse(x.begin(), x.end());
    for (int &y : x)
        y = d - y;
    return x;
}

// Orbit under coordinate permutations and simultaneous reflection.
template <size_t n> int mass(const array<int, n> &x) {
    int a = 1, run = 0;
    for (size_t i = 0; i < n; ++i) {
        run = (i && x[i] == x[i - 1]) ? run + 1 : 1;
        a = a * (i + 1) / run;
    }
    return a * (x == flip(x) ? 1 : 2);
}

template <size_t n> vector<array<int, n>> words() {
    vector<array<int, n>> w;
    array<int, n> x{};
    while (true) {
        w.push_back(x);
        int j = n - 1;
        while (j >= 0 && x[j] == d)
            --j;
        if (j < 0)
            return w;
        int b = x[j] + 1;
        while (j < int(n))
            x[j++] = b;
    }
}

enum Role { Outside, Common, X1, X2, Y1, Y2, X3, Z };

// For each pair of digits u <= v with u >= 4 and u+v=half-3
// the switch table has the same six rows. The extra class index
// distinguishes different pairs, including when u=v.
Role role_of(Type x, int *pair_id = nullptr) {
    if (d % 2 == 0 && rank_of(x) > 7 * half)
        x = flip(x);
    if (d == 23) {
        int r = rank_of(x);
        if (r == 10 || r == 80 || r == 148 || r == 150)
            x = flip(x);
        if (rank_of(x) == 151)
            return Common;
    }
    const int u = x[5], v = x[6];
    if (u >= 4 && u + v == half - 3) {
        if (pair_id)
            *pair_id = u - 4;
        if (x == Type{0, 0, 0, 0, 2, u, v})
            return X1;
        if (x == Type{0, 0, 0, 1, 1, u, v})
            return X2;
        if (x == Type{0, 0, 1, 1, 2, u, v})
            return Y1;
        if (x == Type{0, 1, 1, 1, 1, u, v})
            return Y2;
        if (x == Type{0, 0, 1, 1, 1, u, v})
            return Z;
    }
    int r = rank_of(x);
    bool inner = x[6] <= half - 7 && x[5] + x[6] <= half - 4;
    if (r == half - 1 && !inner)
        return Common;
    if (r == half + 1 && x[2] > 0 && inner)
        return Common;
    if (r == 3 * d + half) {
        for (int side = 0; side < (d == 23 ? 1 : 2); ++side) {
            if (x[4] == d && x[0] == 1 && x[1] == 2 && x[2] >= 4 && x[2] + x[3] == half - 3) {
                if (pair_id)
                    *pair_id = x[2] - 4;
                return X3;
            }
            if (x[4] == d && x[0] > 0 && x[3] <= half - 7 && x[2] + x[3] <= half - 4)
                return Outside;
            x = flip(x);
        }
        return Common;
    }
    return Outside;
}

int choose[d + 8][8];
// Rank the subset {x[0],x[1]+1,...,x[n-1]+n-1} in colex order.
template <size_t n> int index_of(const array<int, n> &x) {
    int r = 0;
    for (size_t i = 0; i < n; ++i)
        r += choose[x[i] + i][i + 1];
    return r;
}

struct Arc {
    int head;
    Dyadic weight;
};

void init_binomials() {
    for (int i = 0; i <= d + 7; ++i) {
        choose[i][0] = 1;
        for (int j = 1; j <= min(i, 7); ++j)
            choose[i][j] = choose[i - 1][j] + choose[i - 1][j - 1];
    }
}

vector<vector<Arc>> read_arcs(const vector<Triple> &active) {
    const int N = active.size();
    vector<vector<Arc>> graph(N);
    // Each eligible position is a separate arc, including ties.
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < 3; ++j) {
            U v;
            cin >> v;
            assert(cin && v <= (U(1) << 40));
            auto x = active[i];
            if (x[j] == d) {
                assert(v == 0);
                continue;
            }
            assert(v > 0);
            ++x[j];
            sort(x.begin(), x.end());
            int h = lower_bound(active.begin(), active.end(), x) - active.begin();
            assert(i < h && h < N && active[h] == x);
            graph[i].push_back({h, {v, -40}});
        }
    }
    return graph;
}

int class_index(Role a, Role b) {
    return (a == X1 && b == Y1)   ? 0
           : (a == X2 && b == Y1) ? 1
           : (a == X2 && b == Y2) ? 2
           : (a == Y1 && b == X3) ? 3
                                  : -1;
}
