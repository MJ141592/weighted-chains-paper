#pragma once
#include "dyadic.h"
#include <array>
#include <functional>
#include <iostream>
#include <numeric>
#include <type_traits>
#include <vector>

using namespace std;
static_assert(d == 23 || d == 24);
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

Role role_of(Type x) {
    if (d == 24 && rank_of(x) > 84)
        x = flip(x);
    if (d == 23) {
        int r = rank_of(x);
        if (r == 10 || r == 80 || r == 148 || r == 150)
            x = flip(x);
        if (rank_of(x) == 151)
            return Common;
    }
    if (x == Type{0, 0, 0, 0, 2, 4, 5})
        return X1;
    if (x == Type{0, 0, 0, 1, 1, 4, 5})
        return X2;
    if (x == Type{0, 0, 1, 1, 2, 4, 5})
        return Y1;
    if (x == Type{0, 1, 1, 1, 1, 4, 5})
        return Y2;
    if (x == Type{0, 0, 1, 1, 1, 4, 5})
        return Z;
    const Type special{1, 2, 4, 5, d, d, d};
    if (x == special || (d == 24 && flip(x) == special))
        return X3;

    int r = rank_of(x);
    if (r == 11 && (x[6] > 5 || x[5] + x[6] > 8))
        return Common;
    if (r == 13 && x[2] > 0 && x[6] <= 5 && x[5] + x[6] <= 8)
        return Common;
    if (r == 3 * d + 12) {
        for (int side = 0; side < (d == 24 ? 2 : 1); ++side) {
            if (x[4] == d && x[0] > 0 && x[3] <= 5 && x[2] + x[3] <= 8)
                return Outside;
            x = flip(x);
        }
        return Common;
    }
    return Outside;
}

int choose[32][8];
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
    for (int i = 0; i <= 31; ++i) {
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
