# Four letters, 67 pairs through dimension 90

**Theorem.** Take any of the 67 pairs $(n,k)$ in the table below.
In $\{0,1,2,3\}^n$ the only largest $k$-separated families are

$$
 A_c=\{x: |x|\equiv c\pmod{3k+1}\},\qquad
 c=\lfloor 3n/2\rfloor\quad\text{or}\quad c=\lceil 3n/2\rceil.
$$

Here $|x|$ denotes the digit sum. For even $n$ the optimum is unique.
For odd $n$ these are two distinct optima. The maximum is

$$
 \sum_{j\equiv c\pmod{3k+1}}[z^j](1+z+z^2+z^3)^n.
$$

Each family is a single rank of the [stack](../../README.md) after
putting words of sum $c+jm$ in copy $-j$ up to a common translation,
where $m=3k+1$. Indeed the stack rank is $|x|+m i$ in copy $i$,
and the range of copy numbers is at most $\lfloor3n/m\rfloor<n/k$.
A forbidden comparison has sum gap from 1 to $3k$, so the candidates
are separated. Reflection interchanges the two choices.

| $n$ | $k$ certified here | Pairs |
|---|---|---:|
| 71–75 | 12–14 | 15 |
| 76–80 | 12–15 | 20 |
| 81–82 | 12–16 | 10 |
| 83–84 | 12–13 | 4 |
| 85–90 | 12–14 | 18 |

The proof uses integer certificates for this table. Nothing about the
other ranges of the four-letter problem is needed to check it.

## The counting argument

Fix $n-k$ coordinates. On the remaining $k$, start with all zeros
and keep incrementing one coordinate by one until all are threes.
Call this a full path. It visits $m$ consecutive ranks, hence meets
each residue exactly once. Any two of its words are comparable and
differ in at most $k$ positions. A separated family can therefore
use at most one.

Write $A^-,A^+$ for the lower and upper choices of central residue.
We construct a positive weight on **every** full path, supplemented
by some single words or pairs taken from such paths. Every weighted
object meets each of $A^-,A^+$ once. The coverage of each word,
meaning the sum of weights of objects containing it, is exactly one
on $A^-\cup A^+$ and strictly greater than one elsewhere.

Summing on $A^-$ shows that the total weight is $|A^-|$. For a
separated family $F$, summing the same weights gives

$$
 |F|\le\sum_{x\in F}\operatorname{coverage}(x)
      =\sum_P w(P)|P\cap F|\le |A^-|.
$$

In particular every maximum family lies in $A^-\cup A^+$ and
meets every full path exactly once.

## Why equality forces whole ranks

Take a word and move one unit of sum from a positive digit to a
different digit below three. There are two full paths agreeing
everywhere except at the choice between the original and the new
word. To see this, include both positions among the $k$ moving
positions. Reach the common predecessor, do the two increments in
opposite orders and continue identically from the common successor.
Exact intersection with both paths forces equal membership.

Such transfers connect each entire rank. To move towards any word
on the same rank, simply transfer from a digit above its target to
one below its target. Thus a maximum family is a union of ranks.
The initial ranks of full paths are every integer from zero to
$3(n-k)$. Each resulting window of $m$ ranks has exactly one
chosen rank. Subtracting consecutive window equations makes the
rank indicators periodic with period $m$. Only the stated
residues are possible.

## The weights on full paths

Write $T=(T_0,T_1,T_2,T_3)$ for the counts of the four digits, and
$M(T)=(\sum T_i)!/\prod T_i!$ for the number of words of that type.
Use $r(T)=T_1+2T_2+3T_3$. A path type records the frozen counts $z$
and the successive active counts $u$. An arc from $u$ changes a
digit $j$ to $j+1$ where $j<3$ and $u_j>0$.

Give the path type total weight

$$
 a_z\prod_{u\ \mathrm{visited}}p_{z+u}
    \prod_{(u,j)\ \mathrm{used}} t_{u,j}.
$$

Divide this weight uniformly among all its labelled realisations.
They exist because each step specifies a digit that is present.
Symmetry under coordinate permutations now lets us compare aggregate
coverage at $T$ with $M(T)$. Every factor is strictly positive, so
all labelled full paths occur.

The data for [71 to 82](four.json.xz) and [83 to 90](through90.json.xz)
contain one pair of integer arrays per
$(n,k)$. Divide the first by $2^{44}$ to obtain $p$, the second
by $2^{36}$ to obtain $t$. Types are sorted lexicographically by
their nondecreasing digit strings. List the available arcs at each
type in increasing $j$. For $a_z$, form

$$
 b=\left\lfloor\frac{2^{2k+56} M(z)}{3k+1}\right\rfloor,
 \qquad s=\max(0,\operatorname{bitlength}(b)-58),
 \qquad a_z=\lfloor b/2^s\rfloor\,2^{s-56}.
$$

Fix $z$. Sum the prefix weights $f(u)$ including the vertex factor
at $u$ and the initial $a_z$, and the suffix weights $b(u)$ including
the vertex factor at $u$. These sums are computed in opposite
directions by multiplying along arcs and adding over alternatives.
With $s(u)$ the suffix sum **before** multiplying by $p_{z+u}$,
the total visiting $u$ is $f(u)s(u)$. The total traversing
$u\to v$ is $f(u)t_{u,j}b(v)$.

[The C++ program](four.cpp) adds these quantities over all frozen
types, bounding visits from below and the central quantities used
below from above. [The Python program](four.py) checks that the lower
bound exceeds $1.0001M(T)$ at every type off the two chosen residues.

## Completing the cover exactly

For even $n$ there is just one central residue. Check that its
upper bounds are at most $M(T)$. Make up the difference between
$M(T)$ and the **actual** path coverage with singletons.

For odd $n$ each full path contains two central words. Regard them
as an ordered pair from $A^-$ to $A^+$. There are just four possible
changes of type.

* If the first word is internal or initial, increment a single digit
  of value 0, 1 or 2. The arc formula above counts the weight.
* If the first word is last on the path, reset its $k$ active threes
  to zeros. The weight is the sum of the full path weights for this
  frozen type. The two words are still a forbidden pair.

For each type edge $(T,T')$ round the computed upper bound on
this pair weight upwards to a multiple $U(T,T')$ of $2^{-64}$.
We can increase the actual weight to this amount by adding just
the forbidden pairs, uniformly among their labelled realisations.
This operation changes no outside coverage.

Subtract the row and column sums of $U$ from the respective
$M(T)$ and $M(T')$. The checker verifies that all remainders are
nonnegative and routes them exactly on the same bipartite graph
by maximum flow, with integer capacities in units of $2^{-64}$.
An additional unit of flow is another unit of pair weight,
again distributed uniformly. Thus both sides receive exactly their
prescribed totals. Only the full paths need to be positive for
the equality argument above.

See the [verification instructions and arithmetic](README.md).
