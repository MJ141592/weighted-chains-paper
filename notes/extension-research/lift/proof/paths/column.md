# Four letters and separation twelve in every dimension

**Theorem.** For $d=3$, $k=12$ and every $n\ge12$, the width of the
[stack](../../README.md) is

$$
 \sum_{j\equiv\lfloor3n/2\rfloor\pmod{37}}
          [z^j](1+z+z^2+z^3)^n .
$$

The only projections of largest antichains are the complete digit-sum
residues of $\lfloor3n/2\rfloor$ and $\lceil3n/2\rceil$ modulo 37.
These coincide for even $n$.

**A second theorem.** A separated family supported on **any three
consecutive residues** modulo 37 satisfies the same upper bound.
Equality requires one of those same complete central residues.
In particular a proposed improvement for $k=12$ would have to
violate the cycle test and also use residues outside every such
triple. Both results are computer-assisted. Neither bounds all
separated families. The [full-path results](four.md) give unrestricted
bounds in the individual dimensions listed there.

The second assertion genuinely adds families. For example in
dimension 13 take

$$
 (0^{12},1),\qquad (1,3^{12}),\qquad (2,0^{12}).
$$

Here powers indicate repetitions. The sums are $1,37,2$.
The first word is below the second in all 13 positions. The third
is incomparable with both. This is a separated family, but the
cycle in the displayed order has costs $0,1,1$ and cannot lift.

## The idea

Walk on words using only two moves.

1. Raise any digit by one.
2. Reset twelve threes to zeros.

Both moves advance the sum by one modulo 37. On a closed walk every
reset pays for exactly 36 ordinary moves on average. A liftable family
can meet the walk at most once per reset on average. Indeed, between
two successive selected occurrences the number of resets is at least
the number of groups of twelve needed to account for the digits that
decreased. Apply the [cycle test](../README.md#1-the-two-problems-differ-by-the-length-of-the-cycles-we-test)
to a simple cycle. If it has just one selected word, use that a cycle
needs at least one reset. Split a general closed walk into simple
cycles, counting occurrences with multiplicity.

So we want a collection of weighted walks covering every word at
least once, with coverage exactly one on a central residue. We can
specify it just by edge weights, with equal inflow and outflow at
each word. Such a **circulation** splits into weighted cycles by
repeatedly subtracting the smallest edge weight on a positive cycle.
A cycle of length $37s$ has $s$ resets and meets each residue $s$
times. Thus the total cost, counted in resets, equals the size of
the central residue. Summing the bound over the cycles gives the
theorem's upper bound. Taking the whole residue attains it.

This explains why the calculation is smaller than for unrestricted
families. The [full paths](four.md#the-counting-argument) each form a
cycle with one reset. Here we can use cycles with arbitrarily many
resets and need only keep track of adjacent words.

## How the same calculation handles three residues

A reset in the middle of a walk can be troublesome. Suppose the
previous step raised some digit from two to three. If we then
reset twelve **other** threes, the first and last words of the two
steps are incomparable. But if the reset includes the new three,
the first and last words are comparable and differ in just twelve
places. We will make this latter choice when counting triples.

Record each word by its **type**, the four counts of its digits.
Flows between types stand for total weights. For each reset $t\to u$,
let $z$ be the type obtained from $t$ by lowering one three to two,
and let $w$ be the type obtained from $u$ by raising one zero to one.
We impose two more inequalities on the flow.

$$
                f(z,t)\ge f(t,u),\qquad f(u,w)\ge f(t,u).       \tag{*}
$$

Choose any three consecutive residues. For each type in the middle
residue, pair its incoming and outgoing flows, splitting weights
as needed. Pair every incoming reset with an increment of a zero,
and every outgoing reset with an incoming increment of a two.
These reservations are disjoint, and (*) is exactly what is needed.
Pair the remaining ordinary steps in any proportions with the right
margins.

Every resulting triple of types can be realised by three labelled
words such that **at most one** can be selected. For two ordinary
moves any realisation works since at most two digits change. For
a reset and an ordinary move choose the ordinary move within the
reset positions, as above. Either order gives three words on a
chain changing only those twelve digits. Split the mass uniformly
over all these compatible realisations. Permutation symmetry gives
each word at a type the same weight. Thus the cover at each of
the three residues is preserved. This argument uses a fresh pairing
for the given three residues. It need not produce simultaneous
labelled choices throughout a long walk.

All residues have the same total throughput. That total is the size
of the central residue in our final circulation. The triples therefore
prove the second upper bound, even if none of the chosen residues
is central.

## Why positivity gives all the equality cases

We will give **every allowed edge** positive weight. Any particular
full path followed by its reset can be subtracted with a small positive
coefficient before decomposing the remaining circulation. An optimal
projection must therefore meet every full path exactly once.

For the three-residue assertion we arrange positive weight on every
triple obtained by restricting a full path to the three residues,
reading the path cyclically with its reset. To do so, give positive
flow to every edge and make (*) strict wherever the middle type has
both ordinary predecessors and ordinary successors. Couple the
remaining ordinary flows by the product of their marginals divided
by their common total when positive. This uses every pair of ordinary
steps with positive residual mass. The uniform choice of compatible
labels then includes every triple in question. Hence equality again
forces intersection exactly once with every full path, since the
family is supported on these three residues.

Comparing paths that interchange two increments forces equal
membership within each rank. Comparing consecutive windows of 37 ranks makes membership
periodic. This is the [exchange argument](four.md#why-equality-forces-whole-ranks),
so just one complete residue is chosen.

Only the central residue or residues have maximum size. Here are the
strictness details for [cyclic unimodality](../README.md#2-rank-and-the-lym-inequality).
At dimension two counts decrease strictly with circular distance from
the centre until reaching zero. Suppose this holds in dimension $j-1$.
The difference between adjacent counts at $b+1$ and $b$ in dimension
$j$ is the old count at $b+1$ minus the old count at $b-3$. Relative
to their centres these two comparisons have the same midpoint. If
that midpoint has circular distance $s$ from the centre, $0<s<37/2$,
the nearer old point has distance $|s-2|$ and is on the same side
of the comparison as the nearer new point. If the nearer new count
is positive, $|s-1/2|\le3j/2$, so $|s-2|\le3(j-1)/2$ for $j\ge3$.
The nearer old count is positive too. This gives strict decrease by
induction, with ties across the centre itself or its antipode.

## Recording word counts by polynomials

Use variables $X_0,\ldots,X_3$ recording digit multiplicities.
Put $S=\sum X_i$. In $S^n$ the coefficient of $X^t$ is the number
of words of type $t$. A circulation on types can be distributed
uniformly on all labelled realisations of each edge. Permutation
symmetry gives every word of one type the same coverage.

For a nonnegative homogeneous polynomial we ask for a circulation
whose throughputs are at least the coefficients. An **exact** one
has equality everywhere. A **cover** with specified peaks requires
equality only at those residues. The peaks for degree $a$ and shift
$i$ are the floor and ceiling of $(3a+i)/2$ modulo 37.

In all cases we also require (*). This is preserved under freezing,
since adding the same type to $z,t,u,w$ preserves the three moves
and their positions relative to the reset. Equivalently one may
form the triples first and then freeze extra digits. Reflection
interchanges the two inequalities.

Adding covers adds their bounds when the peaks agree. Multiplying by
a monomial of type $u$ freezes the indicated extra digits, adding
$\rho(u)=u_1+2u_2+3u_3$ to each peak. An exact circulation can
therefore be multiplied by any nonnegative polynomial of fixed degree.
Reflection interchanges variables $X_j,X_{3-j}$ and reverses every
edge, taking a cover to a cover with reflected peaks.

## One column suffices

Use the matrix of the four-letter principal-minor argument.
Set $R=36$. On indices $0,\ldots,R-1$ use the matrix

$$
 H_{ij}= X_{(i+3-j)/2}
 \quad\text{if}\quad
 |i-3|\le j\le\min(i+3,2(R-1)-i-3),\quad
 j\equiv i+3\pmod 2
$$

and zero elsewhere. Put

$$
 D=\det(SI-H),\qquad F=\operatorname{adj}(SI-H)e_0 .
$$

Only the first column of the adjugate is used. It satisfies

$$
 S F_i = \mathbf1_{i=0} D + \sum_j H_{ij} F_j.             \tag{1}
$$

A starting identity in dimension 72 lets us use the **same 36
entries** at every step. In a term $X^u F_i$ we require

$$
                 2\rho(u)-3|u|=-i .                       \tag{2}
$$

Thus the peaks of the degree-35 polynomial $F_i$ with shift $i$
become the global central residues. A move $i\to j$ appends a
digit with twice its value minus three equal to $i-j$, preserving
(2). The determinant term is exact and may absorb any unused digits.

Here is what the [integer computation](column.py) proves.

* $D$ has an exact circulation.
* Every $F_i$ has a cover with shift $i$.
* With nonnegative polynomials $C_i$ of degree 37, supported on (2),
  and reflection denoted by a bar, there is an identity

$$
 S^{72}=T+\tfrac12(B+\bar B),\qquad B=\sum_{i\ {\rm odd}}C_i F_i, \tag{3}
$$

where $T$ has an exact circulation positive on every edge with
the strictness required for triples.

Multiply (3) by $S^{n-72}$ for $n\ge72$. Expand the $F$ terms by
(1) one factor at a time, using (2), and reflect the same expansion
on the other side. Every resulting term now has the required
circulation. Moreover $S^{n-72}T$ gives positivity on **every**
edge and positivity on every triple from a full path. Choose 72
positions including the twelve moving ones and freeze the others.
This proves both theorems in all those dimensions. For
$12\le n<72$ the computation checks the desired positive cover
directly on $S^n$, again with the strictness for triples.

## How to reproduce the finite proof

Run the following from the repository root with Python 3.10 or newer
and assertions enabled. The program uses the standard library. The
only extra data are [261 choices of bounds](column.json) for the
flows. The options shown separately split the calculation at 72.

~~~sh
cd notes/extension-research/lift/proof/paths
python3 -B column.py --small
python3 -B column.py --transfer
~~~

### Computing the polynomials

Expand $\det(sI-H)=\sum_{j=0}^{36}d_j s^{36-j}$ along the first
remaining row, with the indeterminate $s$ distinct from $S$.
Remember which columns remain. A column more than three below
the first row index is unreachable. Exponents are packed as
base-73 numbers since no degree exceeds 72.

Starting with $v_{-1}=0$, compute

$$
                  v_j=d_j e_0+H v_{j-1}.
$$

The last vector $v_{36}$ is checked to vanish. Thus
$F=\sum_{j=0}^{35}S^{35-j}v_j$ satisfies (1), which is all
the transfer needs. The code checks all coefficients used as
demands are nonnegative.

### Finding the starting identity

For a polynomial $P$ let $P[b]$ be the sum of its coefficients
on residue $b$. A necessary condition for an exact circulation
is equality of all 37 such sums. Choose the total weight $c_i$
of each $C_i$ by solving the following equations, one per residue,
with a common unknown remainder $v$.

$$
 v+\sum_{i\ {\rm odd}}c_i F_i[b-(111-i)/2]=S^{72}[b].
$$

The 18 weights and $v$ are positive rationals. Let $l$ be their
common denominator. For each odd $i$ consider all types
$t=(a,b,c,d)$ of size 37 and rank $(111-i)/2$. Divide the
integer $lc_i$ among them proportionally to

$$
             \frac{37!}{a!b!c!d!}(bc)^3\,17^{b+c}20^{a+d}.
$$

Round down and give the leftover units to a type with largest
weight, breaking ties lexicographically in favour of larger counts
from the left. Dividing by $l$ gives the coefficients of $C_i$.
The factor involving $bc$ reduces the mass on types with few ones
or twos. With just multinomial weights, even before rounding, the
coefficient of type $(13,35,0,24)$ in $(B+\bar B)/2$ would exceed
eight times its coefficient in $S^{72}$.

Compute $2lT$ by subtraction in (3). The verifier checks
$T>S^{72}/80$ coefficientwise and proves the exact circulation
for the resulting integer demands. The rank equations alone would
only show that the totals agree.

### Verifying a flow with the two neighbouring moves

Multiply the integer demands by 12,800 for room to round. For
every reset $t\to u$ define $z,w$ as in (*). Write $b$ for the
least of the four scaled demands. In degree $a$ use the initial
reset limit

$$
 \left\lfloor\frac{1000a\,b}{1000a+85p}\right\rfloor,\quad
 p=\min(10t_2+7t_1+4t_0,\ 10u_1+7u_2+4u_3).
$$

For the indicated $F_i$ and source types in the table replace
this by the listed bit times $b$. These numbers only propose
capacities. The proof checks that the resulting flow exists.

* With reset limit $l'$ reserve $l'$ on both $z\to t$ and
  $u\to w$. Each ordinary edge has at most one such obligation.
  The reset may use up to $l'$.
* For a positive certificate reserve one unit on every reset,
  counting it against its limit. Reserve one extra unit on every
  ordinary edge except the one leaving the all-zero type and the
  one entering the all-three type. At these two endpoints the
  reset reservation already guarantees positivity and there is no
  ordinary pair to couple. Elsewhere the extra unit gives the
  strictness in (*).
* For the remaining flow use two nodes per type, left for outgoing
  and right for incoming. The source supplies the left node with
  the demand minus its outgoing reservations. The right node sends
  the demand minus incoming reservations to the sink. If either
  difference would be negative, the demand may be increased on
  both sides equally only at types allowed excess. Each allowed
  move goes left to right, with the remaining capacity for resets.
* When excess is allowed put a return arc from the right node to
  the left node of the same type. This increases its incoming and
  outgoing flow equally. Also allow an arc from the left node of
  $z$ to the right node of $w$ whenever **both** $t,u$ permit
  excess. Realise this arc as the entire path $z,t,u,w$. It adds
  equally to all three edge weights in (*), preserving the two
  inequalities while increasing the two internal throughputs.

The [integer flow routine](four.py) must saturate all source and
sink arcs. Thus after restoring reservations and expanding the
extra arcs, every type has equal inflow and outflow, the required
coverage and both inequalities (*). In an exact check there are
no return or extra arcs, so each pair of consecutive residues
can be checked separately.

## What remains

The one-column argument is also a test for other separations. Replace
36 by $3k$, 37 by $3k+1$ and use any starting degree $q$ for
which an identity like (3) exists. For a version with extra digits
in reserve one may use $S^h F_i$ and $S^h D$ throughout and start
at degree $q+h$. The identity (1) survives multiplication by $S^h$.

To prove the **unrestricted** result by this route, it would suffice
to establish the corresponding covers by full paths on $k$ moving
coordinates, with exact full-path sums for the determinant and
remainder and positivity for the remainder. This is stronger than
the circulation and the two inequalities checked here. The adjacent
pairings control triples, but they do not ensure that the same twelve
positions suffice throughout a full path.
