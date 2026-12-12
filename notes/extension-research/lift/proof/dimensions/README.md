# Seven cases of the stack conjecture in every dimension

**Theorem.** For each row below and **every** $n\ge k$, the largest
$k$-separated families in $\{0,\ldots,d\}^n$ are exactly the families

$$
 A_r=\{x: |x|\equiv r\pmod{kd+1}\},
 \qquad r=\lfloor nd/2\rfloor\ \text{or}\ \lceil nd/2\rceil .
$$

Here $|x|$ is the sum of the digits. When $nd$ is even the two choices
give the same family, so the optimum is unique. The theorem applies to
all labelled families, including ones that fail the cycle test.

| $d$ | $k$ | Reserved factors $p$ | Largest degree checked | Subsets reached | Distinct flow certificates |
|---:|---:|---:|---:|---:|---:|
| 4 | 2 | 1 | 5 | 7 | 7 |
| 4 | 3 | 1 | 7 | 15 | 13 |
| 4 | 4 | 2 | 10 | 33 | 28 |
| 4 | 5 | 3 | 13 | 77 | 54 |
| 5 | 2 | 0 | 10 | 154 | 113 |
| 6 | 2 | 1 | 7 | 15 | 13 |
| 6 | 3 | 0 | 9 | 74 | 63 |

This proves the [stack conjecture](../../README.md) in these cases.
Indeed, put $m=kd+1$. A forbidden comparison has sum gap between $1$
and $kd$, so $A_r$ is separated. Give a word of sum $r+jm$ copy number
$-j$, translated by a common constant so the smallest is zero. The span
is at most $\lfloor nd/m\rfloor< n/k$. All the resulting stack ranks
are identical, so this is an antichain. The reverse bound holds because
every stack antichain projects to a separated family of the same size.

The idea is a weighted version of counting intersections with chains.
For a separated family we can only count on getting at most one hit
if the chain varies at most $k$ coordinates. So the main job is to
cover every word with these short chains, without wasting any weight
on the proposed optimum. Once this is done, equality on two chains
that differ at just one visit forces the family to take whole ranks.

The proof adapts the principal-minor method from the workspace's
$d=3$ transfer notes. For even $d$ a middle digit causes a real
difficulty with equality. Some of the polynomials omit all words
consisting mostly of that digit. We order the vertices so we can fix
as many such digits as needed **before** using a finite cover. Section 4
shows how this recovers every chain in the original cube.

Run the [integer verifier](verify.py) with Python 3.10 or newer from
the repository root.

~~~sh
python3 -B notes/extension-research/lift/proof/dimensions/verify.py
~~~

## 1. What a cover proves

Write $S=X_0+\cdots+X_d$. Represent a word $x$ by $\prod_i X_{x_i}$.
The coefficient of a monomial in $S^n$ counts all distinct permutations
of a word of that type. The rank of the monomial is $|x|$.

A path fixes some coordinates and raises at most $k$ others from zero
to $d$, one unit at a time. Its polynomial is the sum of its visited
monomials. If it raises exactly $k$ coordinates we call it full.
Every two vertices of a path are comparable and differ in at most
$k$ coordinates. Thus a separated family meets a path at most once.

We will prove an identity

$$
 S^n = F-E, \tag{1}
$$

where $F$ is a nonnegative weighted sum of paths, each meeting each
central residue once. Here $E$ has nonnegative coefficients, zero at
every monomial in a central residue. We will also give **every full
path** positive weight.

To use (1), divide each path weight among all its labelled realisations.
Use the uniform distribution on realisations of the prescribed frozen
type and successive active types. Such realisations always exist since
each step chooses any active digit of the prescribed value. This
distribution is invariant under coordinate permutations. Each word of
a given type therefore receives the same coverage. By (1) every word
gets weight at least one, with equality on both central residues.
Counting incidences on either central residue shows that the total
weight of the paths is $|A_r|$. Counting on any separated family
gives the upper bound $|A_r|$.

## 2. A finite recursion

Put $b=kd-1$. Take $V=\{0,\ldots,b\}$ for odd $d$ and just the even
vertices in this interval for even $d$. Define

$$
 H_{ij}=
 \begin{cases}
 X_{(i+d-j)/2} & |i-d|\le j\le\min(i+d,2b-i-d),\
                    i+d-j\text{ even},\\
 0&\text{otherwise}.
 \end{cases}
$$

For $W\subseteq V$ put $D_W=\det((S I-H)_{W,W})$, including
$D_\varnothing=1$. The precise graph is a choice that makes the finite
checks work. What matters for the induction is that every directed
simple cycle $C$ has a **centred** label product $L(C)$. Indeed,

$$
 \operatorname{rank} L(C)=\sum_{i\to j\in C}(i+d-j)/2=d|C|/2.
$$

Multiplication by a centred monomial freezes additional digits and
shifts both central residues by exactly their sum.

For $v\notin W$ let $B=W\cup\{v\}$. Then

$$
 S D_W = D_B + \sum_{C\ni v} L(C)D_{B\setminus C}, \tag{2}
$$

where the cycles lie in $B$ and include the loop at $v$ if present.
In the determinant for $B$, taking the $S$ term at $v$ contributes
$S D_W$. A permutation cycle of length $h$ through $v$ using the
negative entries of $-H$ contributes sign $(-1)^{h-1}(-1)^h=-1$.
The remaining determinant supplies the complementary factor. Rearranging
gives (2), also for $h=1$.

Order the vertices **without loops first**, then those with loops,
in increasing order within each part. In (2) always take the first
missing vertex. Starting at the empty set, call every subset that can
occur on the right *reachable*. A prefix is an initial segment of this
order, obtained by always taking $D_B$.

For example, at $k=2,d=4$ the order is $0,6,2,4$. From $W=\{0,6\}$
the next vertex is 2. Its loop has label $X_2$, and the two-cycle
through 6 has product $X_0 X_4$. Hence

$$
 S D_{\{0,6\}} =
 D_{\{0,2,6\}} + X_2 D_{\{0,6\}} + X_0 X_4 D_{\{0\}}.
$$

Taking the second term lets us freeze a 2 and stay at exactly the
same subset.

## 3. What the finite certificates check

Reserve $p$ factors of $S$ as in the table. For a reachable $W$ let
$q=p+|W|$ and $a=q-\#\{i\in W:H_{ii}\ne0\}$. The verifier checks

$$
 S^p D_W = F_W-E_W. \tag{3}
$$

* Every path in $F_W$ raises $\min(q,k)$ coordinates. The weights are
  nonnegative. When $q=0$ the empty word gives a path of weight one.
* $E_W$ is nonnegative and vanishes on the central residues in degree
  $q$. For $W=V$ it is identically zero.
* At each prefix, every path that has **at most $a$ middle digits at
  every visit** can be given positive weight simultaneously. For even
  $d$ the middle digit is $d/2$. For odd $d$ there is no restriction.

For the last check we record flows. For each frozen sorted tuple,
vertices are sorted tuples of the active digits. An arc increments a
digit by one and sorts again. With even $d$ and $f$ frozen middle digits
retain an arc $x\to y$ only when

$$
 f+\max(1,\#\text{ middle digits of }x,\#\text{ middle digits of }y)
 \le a .
$$

Every path raising at least one digit visits a middle digit along the
way for even $d$, so this retains all paths specified above. For odd
$d$ retain all arcs. Check conservation at every internal vertex.
A nonnegative flow splits into paths from all zeros to all $d$'s,
since the graph is acyclic. If all retained arcs carry positive flow,
subtract a sufficiently small common weight along every allowed path
before decomposing the rest. This proves the simultaneous positivity
claim. An isolated vertex requires no flow.

The coefficient of a type in $F_W$ is obtained by adding each arc weight
at its tail, including the frozen digits, and the incoming flow at each
terminal vertex. Checking (3) now uses just integer comparisons after
multiplication by the common denominator. Identical polynomials of
the same degree and with the same $a$ share a certificate. The checker
requires positivity if **any** member of the group is a prefix.

## 4. Why this works for arbitrary dimension

Start with $S^{n-p}D_\varnothing$ and keep $S^p$ in reserve. While
a nonreserved factor remains and the subset is proper, apply (2).
Each step uses up one factor. Every extracted cycle is centred.

When the nonreserved factors run out, use (3). Each path hits each
local central residue exactly once. For $q\ge k$ the path visits
$m$ consecutive ranks. For $q<k$ it visits the entire shorter range
from zero through $qd$. Multiplying by the extracted centred monomials
preserves the required visits and the excess condition in (1).

If the subset reaches $V$ first, (3) is exact, and $p+|V|\ge k$.
Expand any remaining factors of $S$ into arbitrary frozen digits.
These need not be centred because the paths are full, hitting every
residue once, and there is no excess. This proves (1).

**Positivity in the original cube.** Fix any desired full path,
including its $n-k$ frozen digits. For odd $d$ take only prefix steps.
If we reach $V$ with extra factors, use any of the frozen digits for
those factors and prescribe the rest in (3).

For even $d$ let $g$ count vertices without loops and put $c=p+g$.
In every even row of the table $c\ge k$, and there is at least one loop.
If $n\le c$, prefix steps alone give $a=n$ and no restriction. Otherwise
take the prefix of length $g$. Write $f$ for the number of middle digits
among the desired frozen digits. At the first loop take its one-cycle
term exactly

$$
 t=\min(f,n-c)
$$

times. This freezes $t$ of those digits and leaves the subset unchanged.
Then take only prefix steps.

If $t=n-c$, we have degree $c$ left and the cap is $c$. Otherwise all
remaining frozen digits avoid the middle digit. At most $k$ active
digits can be middle digits at any time, and the cap stays $c\ge k$
on all further prefixes. If we reach $V$ early, there are enough frozen
digits to absorb every extra factor since $p+|V|\ge k$. Thus in each
case the desired path occurs with positive weight. Splitting symmetrically
among labelled realisations, as in Section 1, preserves this conclusion.

## 5. Equality

A separated family attaining the bound must meet **every** full path
once. Consider a unit transfer between two coordinates in a word.
Before and after the transfer the two words are the two possible
intermediate points when incrementing those coordinates in opposite
orders. Include both among the $k$ active coordinates, and complete the
two-step segment identically on both sides to full paths. Since the
paths differ at only one visit, the two words have the same membership.
Unit transfers connect a whole rank by moving units from surplus to
deficient coordinates. Thus every rank is either all in or all out.

Frozen sums realise every integer from zero to $(n-k)d$. Hence each
window of $m$ consecutive ranks contains exactly one selected rank.
Subtracting neighbouring window equations gives periodicity with
period $m$. The family is one full residue class.

For clarity, only the central residues maximise the class size.
Let $D(t)=\min_{j\in\mathbb Z}|t-jm|$. By reflection the count for
residue $r$ depends only on $D(r-nd/2)$. It decreases strictly with
distance until it reaches zero. For $n=2$ this follows from the
triangular counts and $m\ge 2d+1$. For the induction step compare the
counts in dimension $n+1$ at successive distances $x,x+1\le m/2$,
using ranks $(n+1)d/2-x$ and one less. Subtracting the two convolutions
with one digit leaves the old count at distance $D(d/2-x)$ minus
the old count at $D(d/2+1+x)$. The former distance is smaller.
Indeed for $u=x+1/2$ and $v=(d+1)/2$ we have $0<u,v<m/2$ and
$|v-u|<\min(v+u,m-v-u)$. If $x\le(n+1)d/2$ the closer old distance
is at most $nd/2$ and its count is positive. Farther out both new
counts vanish. This proves the strict assertion and finishes the
classification. $\square$

## Data format and reproducibility

Each compressed JSON file is named by $k,d$ in that order. Its contents
are $[k,d,p,\mathrm{rows}]$. A row gives the sorted elements of $W$,
a positive denominator and the list of arc numerators. The frozen tuples
are in lexicographic order, then the active tuples in lexicographic order,
then the distinct digits that can be incremented in increasing order.
Omit arcs excluded in Section 3. Zero numerators are allowed away from
prefixes. No numerical solver or external package is used to verify
the result.

The weights were found by solving linear programs for the flows and
repairing rounded weights. Conservation was restored within each frozen
network. Signed path corrections fixed the totals on individual ranks.
Finally, routing weight the other way around a two-step diamond changed
the coverage at just its two intermediate types. This permits correcting
individual coefficients without changing rank totals. The data themselves,
checked against (2) and (3), are sufficient for the proof.
