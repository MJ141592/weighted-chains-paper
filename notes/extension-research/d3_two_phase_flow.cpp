// Exact matching for all labelled k-separated families on two rank residues in
// {0,1,2,3}^n, with period 3k+1. GMP supplies arbitrary-precision capacities.
// Build: c++ -O3 -std=c++17 d3_two_phase_flow.cpp -lgmpxx -lgmp -o two_phase
// On Apple Silicon Homebrew add -I/opt/homebrew/include -L/opt/homebrew/lib.
// Run: two_phase n k [--central | --pair r s] [--verbose] [--witness file]
// Without a selector the program tests every pair up to coordinate reflection.
// Each JSON summary counts all residue pairs, with reflections restored.
// --pair prints the exact optimum. --witness saves an optimal type union for it.
// --normalized instead tests whether uniform words on every selected pair of
// phases can be coupled using conflicts. A positive deficit refutes this.
//
// The labelled conflict graph between two fixed types is biregular by permutation
// symmetry. Therefore opposing type densities of any separated set sum to at
// most one. A common uniform threshold on the left densities and complementary
// strict threshold on the right round to an independent type union with the same
// expected weight. Thus a minimum weighted vertex cover of the type graph gives
// the exact labelled optimum. Max flow computes the cover. The program checks
// its weight, independence and the primal flow balances in integer arithmetic.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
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
        require(edges.size() + 2 <= std::numeric_limits<int>::max(), "too many arcs");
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
    std::vector<char> reachable(int start, bool backward, bool internal) const {
        std::vector<char> visited(head.size());
        std::vector<int> work{start};
        visited[start] = true;
        for (size_t i = 0; i < work.size(); ++i) {
            for (int a = head[work[i]]; a >= 0; a = edges[a].next) {
                int v = edges[a].to();
                if ((internal && v < 2) || visited[v] || !edges[a ^ int(backward)].usable()) continue;
                work.push_back(v);
                visited[v] = true;
            }
        }
        return visited;
    }

    size_t arc_count() const { return edges.size() / 2; }

    template<class Visitor> void outgoing(int u, Visitor visit) const {
        for (int a = head[u]; a >= 0; a = edges[a].next) {
            if (!(a & 1)) visit(edges[a].to(), edges[a ^ 1].cap);
        }
    }
};

struct Type {
    std::array<int, 4> count;
    int rank;
    Integer mass;
};

long long tetrahedral(int n) {
    return (n + 1LL) * (n + 2) * (n + 3) / 6;
}

int type_index(int n, int a, int b, int c) {
    return static_cast<int>(tetrahedral(n) - tetrahedral(n-a)
        + b * (n-a+1) - b * (b-1) / 2 + c);
}

struct PairResult {
    Integer optimum, deficit;
    bool other_central_maximizer = false;
    size_t conflict_edges = 0;
};

class TwoPhaseSearch {
    int n;
    std::vector<Type> types;
    std::vector<std::vector<int>> phase;
    std::vector<std::vector<std::array<int, 4>>> jumps;
    std::vector<int> right_index;

public:
    int modulus, central, upper_central;
    std::vector<Integer> mass;

    TwoPhaseSearch(int n, int k) : n(n), phase(3*k+1), jumps(3*k+1),
        right_index(tetrahedral(n), -1), modulus(3*k+1), central(3*n/2 % modulus),
        upper_central((3*n+1)/2 % modulus), mass(modulus) {
        std::vector<std::vector<Integer>> choose(n+1);
        for (int i = 0; i <= n; ++i) {
            choose[i].resize(i+1, 1);
            for (int j = 1; j < i; ++j) choose[i][j] = choose[i-1][j-1] + choose[i-1][j];
        }
        types.reserve(tetrahedral(n));
        Integer total = 0;
        for (int a = 0; a <= n; ++a) for (int b = 0; b <= n-a; ++b)
            for (int c = 0; c <= n-a-b; ++c) {
                int d = n-a-b-c, rank = b+2*c+3*d;
                Integer weight = choose[n][a] * choose[n-a][b] * choose[n-a-b][c];
                int i = static_cast<int>(types.size());
                require(i == type_index(n,a,b,c), "type indexing");
                phase[rank % modulus].push_back(i);
                mass[rank % modulus] += weight;
                total += weight;
                types.push_back({{a,b,c,d}, rank, weight});
            }
        require(total == (Integer(1) << (2*n)), "multinomial total");
        require(mass[central] == *std::max_element(mass.begin(), mass.end()), "central phase size");

        // The three upper cumulative count increments of comparable types are
        // nonnegative, sum to the rank change, and are at most k. After matching
        // equal digits, the two unmatched multisets can still be paired in sorted
        // order. Thus the least possible Hamming distance is half the L1 change.
        for (int a = 0; a <= k; ++a) for (int b = 0; b <= k; ++b) for (int c = 0; c <= k; ++c) {
            int distance = a + std::abs(a-b) + std::abs(b-c) + c;
            if (a+b+c && distance <= 2*k) jumps[a+b+c].push_back({-a, a-b, b-c, c});
        }
    }

    bool is_central(int r) const { return r == central || r == upper_central; }

    std::pair<int,int> reflection(int r, int s) const {
        int x = (3*n-r) % modulus, y = (3*n-s) % modulus;
        return {std::min(x,y), std::max(x,y)};
    }

    PairResult solve(int r, int s, bool normalized, const std::string &witness) {
        if (mass[r] > mass[s]) std::swap(r,s);
        const int left = static_cast<int>(phase[r].size()), right = static_cast<int>(phase[s].size());
        const int first_right = 2 + left, vertices = first_right + right;
        const int gap = (s-r+modulus) % modulus;
        const size_t max_out = jumps[gap].size() + jumps[modulus-gap].size();
        FlowNetwork graph(vertices, 2ULL*(left+right) + left*max_out);
        const Integer left_scale = normalized ? mass[s] : Integer(1);
        const Integer right_scale = normalized ? mass[r] : Integer(1);
        for (int j = 0; j < right; ++j) {
            int i = phase[s][j];
            right_index[i] = first_right + j;
            graph.add(first_right+j, 1, types[i].mass * right_scale);
        }
        for (int j = 0; j < left; ++j) {
            const Type &t = types[phase[r][j]];
            graph.add(0, 2+j, t.mass * left_scale);
            for (int sign : {-1,1}) {
                int step = sign > 0 ? gap : modulus-gap;
                if (t.rank+sign*step < 0 || t.rank+sign*step > 3*n) continue;
                for (const auto &delta : jumps[step]) {
                    std::array<int,4> v;
                    bool valid = true;
                    for (int z = 0; z < 4; ++z) {
                        v[z] = t.count[z] + sign*delta[z];
                        if (v[z] < 0) { valid = false; break; }
                    }
                    if (!valid) continue;
                    int target = right_index[type_index(n,v[0],v[1],v[2])];
                    require(target >= first_right, "invalid conflict target");
                    graph.unlimited(2+j, target);
                }
            }
        }
        Integer demand = mass[r] * left_scale;
        Integer matched = graph.flow(0,1,demand);
        PairResult result;
        result.deficit = demand - matched;
        result.optimum = mass[s] * right_scale + result.deficit;
        result.conflict_edges = graph.arc_count() - left - right;

        std::vector<Integer> balance(vertices);
        for (int u = 0; u < vertices; ++u) graph.outgoing(u, [&](int v, const Integer &flow) {
            require(flow >= 0, "negative flow");
            if (u == 0) require(flow <= types[phase[r][v-2]].mass*left_scale, "left capacity exceeded");
            if (v == 1) require(flow <= types[phase[s][u-first_right]].mass*right_scale, "right capacity exceeded");
            if (u >= 2 && v >= first_right) require(!graph.reached(u) || graph.reached(v), "conflicting cut");
            balance[u] -= flow;
            balance[v] += flow;
        });
        require(balance[0] == -matched && balance[1] == matched, "flow value");
        for (int i = 2; i < vertices; ++i) require(balance[i] == 0, "flow conservation");

        std::ofstream out;
        if (!witness.empty()) {
            out.open(witness);
            require(out.good(), "cannot open witness");
            out << "rank\tzeros\tones\ttwos\tthrees\tword_count\n";
        }
        Integer cut = 0;
        auto select = [&](int i, const Integer &scale) {
            const auto &t = types[i];
            cut += t.mass * scale;
            if (out.is_open()) {
                out << t.rank;
                for (int a : t.count) out << '\t' << a;
                out << '\t' << t.mass << '\n';
            }
        };
        for (int j = 0; j < left; ++j) if (graph.reached(2+j)) select(phase[r][j],left_scale);
        for (int j = 0; j < right; ++j) if (!graph.reached(first_right+j)) select(phase[s][j],right_scale);
        require(cut == result.optimum, "cut weight differs from optimum");
        for (int i : phase[s]) right_index[i] = -1;

        if (normalized || result.optimum != mass[central]) return result;
        if (result.deficit != 0 || !is_central(s) || (mass[r] == mass[s] && !is_central(r))) {
            result.other_central_maximizer = true;
        } else if (mass[r] < mass[s]) {
            // With the smaller side saturated, another optimal type union uses a
            // left vertex lying in a closed residual set disjoint from the sink.
            // A unique maximizing type union forces identical labelled membership
            // by the threshold argument at the head of the file.
            auto reaches_sink = graph.reachable(1,true,false);
            for (int j = 0; j < left; ++j)
                if (!reaches_sink[2+j]) result.other_central_maximizer = true;
        } else {
            // Both full central phases maximize. Closed residual sets give an
            // intermediate optimum precisely when the internal digraph is not
            // strongly connected. If only the two full type unions maximize,
            // threshold rounding forces constant complementary type densities.
            // Every labelled conflict edge then has exactly one endpoint selected.
            // The two central phases are consecutive on the residue circle. Their
            // labelled conflict graph is connected: between ordinary ranks t,t+1,
            // transfer units between two coordinates in two steps. Consecutive
            // such pairs are linked by changing k zeros to threes; the remaining
            // n-k digits can realize every attainable lower rank of such a link.
            // An unpaired extremal rank is a singleton. Connectivity gives exactly
            // the two full labelled families as well.
            auto forward = graph.reachable(2,false,true), backward = graph.reachable(2,true,true);
            for (int v = 2; v < vertices; ++v)
                if (!forward[v] || !backward[v]) result.other_central_maximizer = true;
        }
        return result;
    }
};

int main(int argc, char **argv) {
    require(argc >= 3, "two_phase n k [--central | --pair r s] [--verbose] [--normalized] [--witness file]");
    int n = std::stoi(argv[1]), k = std::stoi(argv[2]);
    require(k >= 2 && k <= n, "require 2 <= k <= n");
    require(n < 2500 && tetrahedral(n) <= std::numeric_limits<int>::max()-2, "too many types for 32-bit indices");
    TwoPhaseSearch problem(n,k);
    bool central_only = false, verbose = false, normalized = false;
    int first = -1, second = -1;
    std::string witness;
    for (int i = 3; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--central") central_only = true;
        else if (arg == "--verbose") verbose = true;
        else if (arg == "--normalized") normalized = true;
        else if (arg == "--pair" && i+2 < argc) {
            first = std::stoi(argv[++i]); second = std::stoi(argv[++i]);
            require(first >= 0 && second >= 0 && first < problem.modulus && second < problem.modulus && first != second,
                    "invalid residue pair");
            if (first > second) std::swap(first,second);
        } else if (arg == "--witness" && i+1 < argc) witness = argv[++i];
        else throw std::invalid_argument("invalid option");
    }
    require(!central_only || first < 0, "choose --central or --pair");
    require(witness.empty() || first >= 0, "--witness requires an explicit --pair");
    int checked = 0, covered = 0, unsaturated = 0, beating_central = 0, extra_maximizers = 0;
    auto start = std::chrono::steady_clock::now();
    for (int r = 0; r < problem.modulus; ++r) for (int s = r+1; s < problem.modulus; ++s) {
        std::pair<int,int> pair{r,s}, reflected = problem.reflection(r,s);
        if (first >= 0 && pair != std::make_pair(first,second)) continue;
        if (central_only && !problem.is_central(r) && !problem.is_central(s)) continue;
        if (first < 0 && reflected < pair) continue;
        int multiplicity = first < 0 && reflected != pair ? 2 : 1;
        auto result = problem.solve(r,s,normalized,witness);
        checked++;
        covered += multiplicity;
        unsaturated += multiplicity * (result.deficit > 0);
        if (!normalized) {
            beating_central += multiplicity * (result.optimum > problem.mass[problem.central]);
            extra_maximizers += multiplicity * result.other_central_maximizer;
        }
        if (first >= 0 || verbose || (!normalized && result.optimum > problem.mass[problem.central])) {
            std::cout << "{\"r\":" << r << ",\"s\":" << s << ",\"mass_r\":\"" << problem.mass[r]
                << "\",\"mass_s\":\"" << problem.mass[s] << "\",\"H\":\"" << problem.mass[problem.central]
                << "\",\"deficit\":\"" << result.deficit << "\",\""
                << (normalized ? "scaled_optimum" : "optimum") << "\":\"" << result.optimum
                << "\",\"conflict_edges\":" << result.conflict_edges << "}" << std::endl;
        }
    }
    double seconds = std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cout << "{\"n\":" << n << ",\"k\":" << k << ",\"normalized\":" << (normalized ? "true" : "false")
        << ",\"representatives\":" << checked << ",\"pairs\":" << covered << ",\"unsaturated\":" << unsaturated;
    if (!normalized) std::cout << ",\"exceeding_central\":" << beating_central
        << ",\"noncentral_equalities\":" << extra_maximizers;
    std::cout << ",\"seconds\":" << seconds << "}" << std::endl;
    return beating_central || extra_maximizers;
}
