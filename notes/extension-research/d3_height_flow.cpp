// Exact flow test for increasing-height fibres in {0,1,2,3}^n.
// With GMP installed, build from the repository root using
// c++ -O3 -std=c++17 notes/extension-research/d3_height_flow.cpp -lgmpxx -lgmp -o /tmp/d3_height_flow
// Homebrew on Apple Silicon also needs -I/opt/homebrew/include -L/opt/homebrew/lib.
// Usage: d3_height_flow n k [--strict | phase [witness.tsv]]
// Ordinary mode tests cardinality at the lower central phase by default. A positive
// flowDeficit gives the exact gain of the feasible binary marking in the minimum cut.
// An explicit phase allows writing that marking, with its integer potential, as TSV.
// In --strict mode zero flowDeficit certifies that the only maximizing labelled
// fibres are the central residues. A positive strict deficit needs an ordinary run
// to decide the cardinality question. All zero-deficit results verify the extracted
// circulation with exact arithmetic, including node throughput and total reset flow.
#include <algorithm>
#include <array>
#include <chrono>
#include <limits>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = mpz_class;

void require(bool condition, const char *message) {
    if (!condition) throw std::runtime_error(message);
}

class FlowNetwork {
    struct Edge {
        int endpoint, next;
        Integer cap;
        int to() const { return endpoint < 0 ? ~endpoint : endpoint; }
        bool unlimited() const { return endpoint < 0; }
        bool usable() const { return unlimited() || cap != 0; }
    };
    std::vector<Edge> edges;
    std::vector<int> head, cursor, level, queue;
    int rounds = 0;

    bool levels(int source, int sink) {
        std::fill(level.begin(), level.end(), -1);
        level[source] = 0;
        int front = 0, end = 0;
        queue[end++] = source;
        while (front < end) {
            int u = queue[front++];
            if (level[sink] >= 0 && level[u] >= level[sink]) break;
            for (int a = head[u]; a >= 0; a = edges[a].next) {
                const Edge &e = edges[a];
                if (level[e.to()] >= 0 || !e.usable()) continue;
                level[e.to()] = level[u] + 1;
                queue[end++] = e.to();
            }
        }
        return level[sink] >= 0;
    }

    void push(int arc, const Integer &amount) {
        if (!edges[arc].unlimited()) edges[arc].cap -= amount;
        if (!edges[arc^1].unlimited()) edges[arc^1].cap += amount;
    }

    Integer augment(int u, int sink, const Integer &limit) {
        if (u == sink) return limit;
        for (int &a = cursor[u]; a >= 0; a = edges[a].next) {
            Edge &e = edges[a];
            if (level[e.to()] != level[u] + 1 || !e.usable()) continue;
            Integer sent = augment(e.to(), sink, e.unlimited() ? limit : std::min(limit, e.cap));
            if (sent > 0) {
                push(a,sent);
                return sent;
            }
        }
        return 0;
    }

public:
    explicit FlowNetwork(int n, size_t reserve_edges)
        : head(n, -1), cursor(n), level(n), queue(n) { edges.reserve(reserve_edges); }

    void add(int u, int v, const Integer &cap, bool unlimited = false) {
        int e = static_cast<int>(edges.size());
        edges.push_back({unlimited ? ~v : v, head[u], cap});
        edges.push_back({u, head[v], 0});
        head[u] = e;
        head[v] = e ^ 1;
    }

    void unlimited(int u, int v) { add(u, v, 0, true); }

    Integer flow(int source, int sink, const Integer &target) {
        Integer total = 0;
        while (levels(source, sink)) {
            ++rounds;
            cursor = head;
            for (;;) {
                Integer sent = augment(source, sink, target);
                if (sent == 0) break;
                total += sent;
            }
        }
        return total;
    }

    bool reached(int u) const { return level[u] >= 0; }
    int level_rounds() const { return rounds; }

    template<class Visitor> void outgoing(int u, Visitor visit) const {
        for (int a = head[u]; a >= 0; a = edges[a].next) {
            if (!(a & 1)) visit(edges[a].to(), edges[a ^ 1].cap);
        }
    }
};

struct Type {
    int t0, t1, t2, t3, rank;
    Integer mass;
};

int tetra(int r) { return static_cast<int>((r+1L) * (r+2L) * (r+3L) / 6); }
int index_type(int n, int a, int b, int c) {
    return tetra(n) - tetra(n-a) + b*(n-a+1) - b*(b-1)/2 + c;
}
int floor_div(int r, int m) { return r >= 0 ? r/m : -((-r+m-1)/m); }

int main(int argc, char **argv) {
    if (argc < 3 || argc > 5) throw std::invalid_argument("n k [--strict | phase] [witness.tsv]");
    int n = std::stoi(argv[1]), k = std::stoi(argv[2]);
    require(1 <= k && k <= n, "require 1 <= k <= n");
    require(n < 1000 && 14LL*tetra(n)+4 <= std::numeric_limits<int>::max(),
            "too many edges for 32-bit graph indices");
    int m = 3*k+1;
    bool strict = argc >= 4 && std::string(argv[3]) == "--strict";
    int central = argc >= 4 && !strict ? std::stoi(argv[3]) : (3*n/2) % m;
    int upper = strict ? ((3*n+1)/2) % m : central;
    require(!strict || argc == 4, "a witness file is available in the ordinary test only");
    require(central >= 0 && central < m, "invalid phase");
    int count = tetra(n), source = 2*count, sink = source+1;
    // There are at most 5*count throughput and transition strictness requirements.
    // Summing one integral optimal witness for each attainable strict requirement
    // suffices to make every attainable positive margin at least one.
    long scale = strict ? 5L * count + 1 : 1;
    Integer candidate = 0, word_count = 0;
    Integer supply_total = 0, demand_total = 0;
    std::vector<Type> types;
    types.reserve(count);
    std::vector<std::vector<Integer>> choose(n+1);
    for (int r = 0; r <= n; ++r) {
        choose[r].resize(r+1, 1);
        for (int s = 1; s < r; ++s) choose[r][s] = choose[r-1][s-1] + choose[r-1][s];
    }
    // Vertex 2*i is the input copy, and 2*i+1 the output copy, of type i.
    // Subtract each required throughput or transition lower bound to obtain
    // a flow with the two auxiliary terminals. Saturating their arcs is feasibility.
    FlowNetwork network(2*count+2, 14UL*count);
    auto start = std::chrono::steady_clock::now();
    for (int a = 0; a <= n; ++a) for (int b = 0; b <= n-a; ++b)
        for (int c = 0; c <= n-a-b; ++c) {
            int d = n-a-b-c, r = b+2*c+3*d, i = index_type(n, a,b,c);
            require(i == static_cast<int>(types.size()), "type indexing");
            Integer mass = choose[n][a] * choose[n-a][b] * choose[n-a-b][c];
            types.push_back({a,b,c,d,r,mass});
            word_count += mass;
            if (r%m == central) candidate += mass;
            else network.unlimited(2*i, 2*i+1);
            Integer demand = mass * scale + int(strict && r%m != central && r%m != upper);
            int out_lower = strict && upper != central && r%m == central ? (a>0) + (b>0) + (c>0) + (d>=k) : 0;
            int in_lower = strict && upper != central && r%m == upper ? (b>0) + (c>0) + (d>0) + (a>=k) : 0;
            network.add(source, 2*i+1, demand-out_lower);
            network.add(2*i, sink, demand-in_lower);
            supply_total += demand-out_lower;
            demand_total += demand-in_lower;
            auto advance = [&](int aa, int bb, int cc) {
                network.unlimited(2*i+1, 2*index_type(n,aa,bb,cc));
            };
            if (a) advance(a-1,b+1,c);
            if (b) advance(a,b-1,c+1);
            if (c) advance(a,b,c-1);
            if (d >= k) advance(a+k,b,c);
        }
    require(word_count == (Integer(1) << (2*n)), "multinomial sum");
    require(supply_total == demand_total, "unbalanced lower flows");
    Integer sent = network.flow(source,sink,supply_total), deficit = supply_total-sent;
    std::vector<int> z(count), p(count);
    std::vector<Integer> ins(count), outs(count);
    Integer witness = 0, resets = 0;
    std::ofstream cert;
    if (!strict && argc == 5 && deficit != 0) {
        cert.open(argv[4]);
        require(cert.good(), "open certificate");
        cert << "t0\tt1\tt2\tt3\tz\tp\n";
    }
    int changed = 0;
    for (int i = 0; i < count; ++i) {
        const auto &t = types[i];
        int pivot = (t.rank % m == central), so = network.reached(2*i+1), si = network.reached(2*i);
        z[i] = pivot + so-si;
        p[i] = floor_div(t.rank-central,m) + so;
        require(0 <= z[i] && z[i] <= 1, "cut is not binary");
        if (z[i]) witness += t.mass;
        changed += z[i] != pivot;
        if (cert.is_open()) cert << t.t0 << '\t' << t.t1 << '\t' << t.t2 << '\t' << t.t3 << '\t' << z[i] << '\t' << p[i] << '\n';
    }
    if (!strict) require(witness == candidate + deficit, "cut weight does not equal exact flow deficit");
    for (int i = 0; i < count; ++i) network.outgoing(2*i+1, [&](int j_in, const Integer &flow) {
        int j = j_in/2;
        Integer actual = flow + int(strict && upper != central && types[i].rank % m == central);
        require(!(j_in&1) && j < count, "invalid type destination");
        int delta = types[j].rank - types[i].rank, cost = delta < 0;
        const auto &u = types[i];
        const auto &v = types[j];
        std::array<int,4> change = {v.t0-u.t0, v.t1-u.t1, v.t2-u.t2, v.t3-u.t3};
        require(change == std::array<int,4>{-1,1,0,0} || change == std::array<int,4>{0,-1,1,0}
                || change == std::array<int,4>{0,0,-1,1} || change == std::array<int,4>{k,0,0,-k},
                "invalid type transition");
        require(delta == 1 || delta == 1-m, "invalid rank increment");
        require(p[j]-p[i]+cost >= z[j], "invalid dual inequality");
        ins[j] += actual;
        outs[i] += actual;
        if (cost) resets += actual;
    });
    if (deficit == 0) {
        for (int i = 0; i < count; ++i) {
            int phase = types[i].rank % m;
            Integer demand = types[i].mass * scale;
            require(ins[i] == outs[i] && ins[i] >= demand, "invalid covering circulation");
            if (phase == central || (strict && phase == upper)) require(ins[i] == demand, "pivot mass");
            else if (strict) require(ins[i] > demand, "missing strict coverage");
        }
        require(resets == candidate * scale, "circulation has incorrect cost");
    }
    auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cout << "{\"n\":" << n << ",\"k\":" << k << ",\"phase\":" << central
              << ",\"strict\":" << (strict ? "true" : "false") << ",\"types\":" << count
              << ",\"candidate\":\"" << candidate << "\",\"flowDeficit\":\"" << deficit
              << "\",\"changedTypes\":" << changed << ",\"rounds\":" << network.level_rounds() << ",\"seconds\":" << elapsed << "}" << std::endl;
}
