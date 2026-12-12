# When is the stack exact?

For $d=3$ and $k=12$, the [one-column proof](paths/column.md)
gives the stack width and all maximizing projections in every dimension.
It also bounds every separated family on any three consecutive residues
and identifies all cases of equality.

[Large alphabets](large-alphabets.md) give a sharp split. For $n\le2k$
a middle rank is optimal. For each fixed $n>2k$, a stack beats the best
single rank by a positive fraction for all sufficiently large $d$.
The [seven-coordinate theorem](paths/family.md) classifies all optima on
nine ranks for $k=3$, $d\ge24$, and shows where a larger stack wins.

The [all-dimensions proof and verifier](dimensions/README.md) give the
optimum and all equality cases for every $n\ge k$ when $d=4$ and
$2\le k\le5$, $d=5$ and $k=2$, or $d=6$ and $2\le k\le3$.
The [three-residue theorem](three-residues.md) derives an exact formula
on the three central residues from a matching condition, verified in
43 cubes. The [deletion formula and examples](obstructions.md) show how
much the longer cycle tests cost and why no fixed length cutoff works.

The [conjecture](../README.md) is still open in general. Section 1 gives
an exact criterion for lifting a family and a proof on two adjacent
residues. The [rank band theorem](bands.md) proves equality of the
maxima on a wider set of ranks by moving certain outer words to the
middle. Sections 3 and 4 give a computer-assisted proof for **all**
families in the first three rows. The [path proofs](paths/README.md)
give the last four rows and [67 four-letter cases](paths/four.md).

| $n$ | $k$ | $d$ | Best single stack rank | Stack width and true maximum | Equality |
|---:|---:|---:|---:|---:|:---|
| 5 | 2 | 35 | 1,016,985 | **1,017,045** | At least two optima |
| 5 | 2 | 36 | 1,134,871 | **1,134,991** | Unique |
| 5 | 2 | 56 | 6,386,381 | **6,390,871** | Unique |
| 7 | 3 | 23 | 97,723,024 | **97,723,269** | [Exactly $2\cdot3^{42}$](paths/odd.md) |
| 7 | 3 | 24 | 124,878,027 | **124,878,517** | [Exactly $3^{84}$](paths/seven.md) |
| 7 | 3 | 26 | 198,142,855 | **198,145,125** | [Exactly $3^{126}$](paths/family.md#two-more-unrestricted-cubes) |
| 7 | 3 | 28 | 304,189,033 | **304,194,395** | [Exactly $3^{168}$](paths/family.md#two-more-unrestricted-cubes) |

All sizes count labelled words. The upper bounds include competitors on
any ranks, with any symmetry and with no assumption of a lift.

## 1. The two problems differ by the length of the cycles we test

Let $P=\{0,\ldots,d\}^n$, $2\le k\le n$, $h=\lceil n/k\rceil$ and
$m=kd+1$. Write $D(x,y)$ for the number of coordinates in which $x$ is
strictly larger than $y$, and put

$$
\delta(x,y)=\left\lceil \frac{D(x,y)}{k}\right\rceil .
$$

In the stack $(x,i)\preceq(y,j)$ precisely when $j-i\ge\delta(x,y)$.
Here $0\le i,j<h$. The triangle inequality for $D$ implies the one for
$\delta$, giving transitivity. The only way to have both comparisons is
$i=j$ and $x=y$.

**Cycle test.** A set $F\subseteq P$ lifts to an antichain exactly when
every cyclic list of distinct words $x_1,\ldots,x_\ell$ in $F$ with
$\ell\ge2$ satisfies

$$
\sum_{a=1}^{\ell}\delta(x_a,x_{a+1})\ \ge\ \ell,
\qquad x_{\ell+1}=x_1. \tag{1}
$$

**Proof.** To avoid a comparison from $x$ to $y$, their copy numbers
must satisfy

$$
i(y)-i(x)\le\delta(x,y)-1\qquad (x\ne y). \tag{2}
$$

Adding these inequalities round a cycle cancels all the copy numbers.
Conversely, put a directed edge of length $\delta(x,y)-1$ between every
ordered pair of distinct words in $F$. Add a source with zero-length
edges to every vertex. Condition (1) excludes negative cycles, so the
shortest distances from the source are finite integers and satisfy (2).
Subtract their minimum. The new values lie between zero and $h-1$ by
(2) applied from a minimum to a maximum. The empty set lifts trivially.
$\square$

**Separation is exactly the length-two test.** Incomparable words have
$\delta\ge1$ both ways. For $x<y$, the forward cost is zero and the return
cost is at least two precisely when they differ in more than $k$ places.
Also, copies of the same word are comparable. Thus projection preserves
cardinality and always produces a separated family.

Already for $n=3$, $k=d=2$ the three words

$$
001\ \longrightarrow\ 122\ \longrightarrow\ 200\ \longrightarrow\ 001
$$

give costs $0,1,1$. Only the first pair is comparable, and all three of
its coordinates change. This is a separated family that cannot lift.
The same example works for every $n>k$ and $d\ge2$ by using
$(0^k,1),(1,d^k),(2,0^k)$ and appending zeros. Supersets inherit the
obstruction, so even some inclusion-maximal separated families cannot lift.

The conjecture asks whether **some family of maximum size** passing the
length-two tests also passes every longer test. This would imply that
every largest stack antichain projects to a maximum family. It would
say nothing about lifts of other maximum families.

### A case with full equivalence

Suppose every word in $F$ has sum in two consecutive residues modulo $m$.
Choose $s$ so that

$$
|x|=s+mj_x+u_x,\qquad u_x\in\{0,1\}.
$$

Give $x$ copy number $-j_x$, shifted by a common constant to make the
minimum zero. For a putative stack comparison from $x$ to $y$, let
$t=j_x-j_y\ge0$. Since at most $kt$ coordinates drop,

$$
mt-1\ \le\ |x|-|y|\ \le\ dkt.
$$

Hence $t\le1$. For $t=0$ we have $x\le y$ with sum gap at most one,
impossible for distinct members of a separated family. For $t=1$,
equality forces exactly $k$ drops of size $d$ and no increases, also
forbidden. Thus (2) holds, including the required bound on the span.
This proves equivalence for **every** separated family on these residues.
The three-word example above uses residues $1,0,2$, so this result
cannot be extended to every family on three adjacent residues.

### An alternative formula for the stack width

There is also a test on the whole cube that avoids constructing the stack.
Put $c(x,y)=\delta(x,y)$ off the diagonal and $c(x,x)=1$. Then

$$
\operatorname{width}(\text{stack})
=\min_{\pi\ \text{permutation of }P}\ \sum_{x\in P} c(x,\pi(x)). \tag{3}
$$

For the upper bound, split any permutation into cycles. On one cycle,
skip the words outside a lifted family. If at least two remain, the
triangle inequality and (1) show that the cost of the original cycle is
at least the number retained. If only one remains, the cycle costs at
least one, since a nontrivial cycle cannot increase weakly throughout.

For the reverse bound, let $\pi$ minimise the sum. On $P$ put an edge
from $\pi(x)$ to every $y$ of length $c(x,y)-c(x,\pi(x))$. A negative
cycle would let us reassign those images cyclically and improve $\pi$.
As before let $p$ be integer shortest distances from a new source. Put
$a_x=c(x,\pi(x))-p_{\pi(x)}$ and $b_x=-p_x$. Then
$a_x-b_y\le c(x,y)$ and $\sum_x(a_x-b_x)$ is the minimum cost.
Each $a_x-b_x\le1$. There are at least as many words with difference
one as the minimum cost, and on those words $i(x)=-a_x$ satisfies (2).
Translate the copy numbers as before. This proves (3).

Formula (3) is for the stack. In order to turn it into the desired upper
bound in the cube one still has to handle the longer cycles.

## 2. Rank and the LYM inequality

A *cover* is a strict comparison with nothing strictly between its two
ends. A rank function starts at zero at the minimum and rises by one on
each cover. The words of a fixed rank form a level. See
[Combinatorics notes, §12.2](https://people.csail.mit.edu/jingjin/courses/combinatorics-notes.pdf#page=36)
for the background definitions.

In this stack the rank is

$$
R(x,i)=|x|+mi.
$$

Every strict comparison increases $R$, because $t$ copy changes allow a
loss of at most $kdt$ in word sum. A unit increment within a copy increases
$R$ by one. So does going up a copy while resetting exactly $k$ digits
from $d$ to zero. These moves generate every comparison. Partition the
coordinates that must drop into $t$ batches of at most $k$, padding
each batch to $k$ distinct coordinates, reusing coordinates across batches
if needed. Before each reset raise the chosen digits to $d$ one unit at
a time. After all resets, every digit is at most its target, and unit
increments finish the path. Thus these moves are exactly the covers.

Each stack level projects into a single residue class of $|x|$ modulo $m$.
Every full residue class occurs as a level by taking $R$ equal to the
largest word sum in it, since $nd/m<n/k$. The biggest class is central.
Here is a short proof. Let $a_j(b)$ count words of length $j$ with
sum $b$ modulo $m$. As $b$ moves away from $jd/2$ in circular distance,
$a_j(b)$ is nonincreasing. For $j=0$ this is immediate. Induct using

$$
a_j(b+1)-a_j(b)=a_{j-1}(b+1)-a_{j-1}(b-d).
$$

Relative to the two centres the compared pairs have the same midpoint
$t=b+1/2-jd/2$, with offsets $\pm1/2$ and $\pm(d+1)/2$ respectively.
For $0<u<m/2$ the sign of
$\cos(2\pi(t+u)/m)-\cos(2\pi(t-u)/m)$ is independent of $u$.
So the closer endpoint is on the same side in both comparisons.
Reflection gives equality at a tie. This proves the induction.

The Lubell–Yamamoto–Meshalkin (LYM) bound for a ranked poset would say
that for an antichain $A$ and levels $P_r$,

$$
\sum_r\frac{|A\cap P_r|}{|P_r|}\le1.
$$

This would force the largest level to be optimal. **It fails even when
the largest level happens to be optimal.** Take $n=4$, $k=d=3$ and
hence $m=10$. Rank 10 has $10+1=11$ points in the two copies. Rank 11
has $4+4=8$. Take the six permutations of $2233$ in copy 0 and the
four of $1000$ in copy 1. Every cross comparison would require four
drops, so this is an antichain. Its sum is $6/11+4/8=23/22$.

## 3. The three constructions in the table

For $n=5$, $k=2$ put $r=\lceil5d/2\rceil$ and $s=r-2d-1$.
Use sorted digits $a\le b\le c\le e\le f$ to specify whole permutation
orbits. Write $\bar x$ for coordinatewise reflection $d-x$.

* In copy 2 take the following lower family $B$. On rank $s$ keep the
  words with $c=0$ or $f\ge s-5$. On rank $s+2$ take those with
  $b\ge1$, $a+b+c\ge3$ and $f\le s-6$.
* In copy 1 take the whole middle rank $r$ except the set $H$ where
  $e=f=d$, $a\ge2$ and $c\le s-6$. For even $d$ also remove $\bar H$.
* In copy 0 take $\bar B$ for even $d$. For $d=35$ take rank 159,
  the reflection of the full rank 16.

Within $B$, two unit increments cannot turn three zeros into a triple
of sum at least three, or reduce a large digit. Thus $B$ is an antichain.
A middle word cannot exceed a rank-$s$ word in just two coordinates,
since the gain needed is $2d+1$. From rank $s+2$ the required gain is
$2d-1$. The two smallest digits sum to at least one, so the only way
is to change $0,1$ to $d,d$ and leave the other three digits unchanged.
Those three are all between $2$ and $s-6$, so the middle word is in $H$.
Reflection proves the other side for even $d$. At $d=35$ the gap from
rank 88 to 159 is 71, larger than 70. In every case all five digits
decrease from any upper word to any lower word, exceeding the allowance
of four across two copies. This proves the claimed lift.

| $d$ | $s$ | Kept at $s$ | Added at $s+2$ | Full middle | Removed from middle, total | Upper family |
|---:|---:|---:|---:|---:|---:|---:|
| 35 | 17 | 690 | 6,085 | 1,006,155 | 730 | 4,845 |
| 36 | 17 | 690 | 6,085 | 1,122,901 | 1,460 | 6,775 |
| 56 | 27 | 790 | 35,500 | 6,323,451 | 5,160 | 36,290 |

Reflection gives a different construction for $d=35$ using rank 87.
The next section proves the upper bounds without assuming any of these
rank choices.

## 4. Proof of the upper bounds by weighted chains

Freeze three coordinates. In the other two, take a path from $(0,0)$
to $(d,d)$ by unit increments. Every separated family meets this chain
at most once. Give such chains and singletons nonnegative weights
$\lambda_C$, and let $v(x)=\sum_{C\ni x}\lambda_C$. Whenever each
$v(x)\ge1$, we have

$$
 |F|\le\sum_{x\in F} v(x)=\sum_C\lambda_C |F\cap C|\le\sum_C\lambda_C. \tag{4}
$$

A word covered strictly more than once cannot belong to a family attaining
the total weight. The rest of the proof constructs and checks the weights
for (4). It does not rely on a numerical optimisation result.

### Compactly specifying the chains

Average each path over coordinate permutations and global reflection
(reversing reflected paths). A visit to an orbit $t$ contributes equally
to all $M_t$ words in that orbit. Thus we need at least $M_t$ visits
in total weight for each orbit, counting repetitions. Only the cover
is averaged. The family $F$ stays fixed.

For each sorted frozen triple $u$, keep the lexicographically smaller of
$u$ and its sorted reflection, with weight $w_u$ the number of distinct
labelled triples represented by the pair. Sort the two active digits
after every step, retaining both edges when the digits are equal.
Each path still represents an actual labelled chain by keeping track of
which of the two coordinates moves. Conversely every labelled path is
represented up to permutation and reflection.

At a cell with active pair $(a,b)$ give the edge incrementing digit $z$
the factor $z+1$ if $a+b<d$, and $d-z$ otherwise. Give every cell the
positive integer factor $p_t$ specified by the certificate for the orbit
of its five digits. The unnormalised weight of a path $C$ is

$$
 H_C=w_u\prod_{v\in C}p_{t(v)}\prod_{e\in C}\operatorname{factor}(e).
$$

These factors merely describe a choice of nonnegative weights. They need
no optimality property. The certificates are gzip-compressed text. The
first line gives $d$, the default factor, and the number of overrides.
Each remaining line gives an orbit index and a replacement factor. For
a sorted word $x$ indexed from zero, set

$$
 I(x)=\sum_{j=0}^4\binom{x_j+j}{j+1}.
$$

This is the colexicographic index of the five-element set with entries
$x_j+j$, obtained by counting sets with smaller last element and recursing.
Use the lesser of $I(x)$ and the corresponding index of its sorted
reflection. The checker computes the masses by adding
$5!/\prod_i m_i!$ for every sorted word with digit multiplicities $m_i$.

### The even cases

Call the candidate orbits *marked*. Every path contains at most one mark,
by Section 3. For each marked orbit $t$ let $Z_t$ be the sum of $H_C$
over paths visiting it. Put $B=2^L$ with $L$ equal to 64 plus the maximum
bit length of a $Z_t$, and $q_t=\lfloor B M_t/Z_t\rfloor$.
Give a path visiting mark $t$ the weight $H_C q_t/B$, and give other
paths zero. The coverage in orbit $t$ is $Z_tq_t/B\le M_t$.
Use singletons to bring it up to $M_t$. Each positive path meets a
mark once, so the total cost including singletons is exactly the size
of the candidate.

The following are integer lower bounds on the coverage of **each
individual word** off the candidate. Both exceed one.

| $d$ | Marked orbits | Other orbits checked | $L$ | Minimum coverage off the candidate |
|---:|---:|---:|---:|---:|
| 36 | 5,973 | 368,821 | 2,158 | $4295366132/4294967296$ |
| 56 | 30,917 | 2,943,874 | 3,322 | $4294976129/4294967296$ |

For clarity, these sums can be evaluated without enumerating the paths.
At each vertex compute the sum $P$ of prefix products including its
factor and the sum $S$ of suffix products excluding it. Products omit
$w_u$. Then $w_u PS$ sums $H_C$ through the vertex. This gives all $Z_t$
in the first pass. In a second pass compute also $P'$ and $S'$ by
multiplying each prefix or suffix product by the sum of $q_t$ on its
marked visits, with the current vertex assigned to the prefix.
The contribution at an unmarked vertex is

$$
 w_u(P'S+PS')/B.
$$

The checker rounds each such contribution **down** to a multiple of
$2^{-32}$ before accumulating, then divides by the orbit size and
rounds down once more. Thus (4) applies, and the strict coverage proves
uniqueness among all labelled families.

### The odd case and a limit of the method

For $d=35$ put $W=1{,}017{,}045$. A cover of exact cost $W$ by these
chains is impossible. The following integer score $g(x)$ explains why.
Reflect words of sum greater than 87 before applying the table. Sort
their digits $a\le b\le c\le e\le f$. Unlisted scores are zero.

| Sum | Score |
|---:|:---|
| 15 | 1 |
| 17 | 3 if $c=0$ or $f\ge12$, otherwise 1 if $f=11$ |
| 18 | 1 if $b\ge1$ and $f\le10$ |
| 19 | 2 if $b\ge1$, $a+b+c\ge3$ and $f\le11$ |
| 86 | 1 if $e=35$ |
| 87 | 0 if $b=0$, $c\ge24$ and $f\le33$, otherwise 1 if $e=35$ and 2 in all remaining cases |

The checker sums the scores to $4{,}068{,}182=4W+2$ and verifies that
no path scores more than four. For this last check the best score at
each cell is its score plus the maximum of the predecessor values,
starting with zero before the initial cell. Every chain varying at most
two coordinates extends to a full path. Thus $g/4$ satisfies every such
chain inequality. Multiplying the coverage inequalities by $g/4$ and
adding gives a lower bound $W+1/2$ on the cost of **any** such cover.
The assignment uses fractions of words, so the integer question remains.

Use only paths scoring exactly four. Let $Z$ be the sum of their $H_C$
and $N_t$ their total visits to orbit $t$, weighted by $H_C$.
Give each such path weight $(W+1/2)H_C/Z$. To compute these sums, retain
only the edges preserving best prefix scores and use only faces with
best final score four. The same prefix and suffix products count paths
in this subgraph. Topping up the deficient orbits by singletons costs

$$
 \frac{\sum_t\max\{0,\,2 Z M_t-(2W+1)N_t\}}{2Z}
 \ \le\ \frac{46074}{1000000}.
$$

The checker evaluates the numerator exactly. The total cost is strictly
below $W+1$. Since $|F|$ is an integer, (4) gives $|F|\le W$.
This argument does not classify all equality cases at $d=35$.

### Running the proof

Use a 64-bit C++17 compiler with the GMP C++ bindings. From the
repository root, with GMP in the compiler's search path, run

```sh
set -eo pipefail
proof=notes/extension-research/lift/proof
mkdir -p .context/tmp/lift
c++ -O3 -std=c++17 "$proof/verify.cpp" -lgmpxx -lgmp -o .context/tmp/lift/verify
for d in 35 36 56; do
    gzip -dc "$proof/case-$d.txt.gz" | .context/tmp/lift/verify
done
```

With Homebrew GMP on Apple Silicon, add
`-isystem /opt/homebrew/include -L/opt/homebrew/lib` to the compiler command.
The three successful runs print

```text
Fractional packing 4068182/4
Singleton cost at most 46074/1000000
Maximum 1017045
Marked orbits 5973, denominator 2^2158
Unmarked orbits 368821, minimum coverage at least 4295366132/4294967296
Unique maximum 1134991
Marked orbits 30917, denominator 2^3322
Unmarked orbits 2943874, minimum coverage at least 4294976129/4294967296
Unique maximum 6390871
```

### How the factors were found

For the even cases, write $p_t=\exp(z_t)$ before rounding. Set $z_t=0$
on marks. For other orbits, minimise over $z_t\ge0$ the function

$$
 \sum_{t\ \mathrm{marked}} M_t\log Z_t
 -(1+\varepsilon)\sum_{t\ \mathrm{unmarked}} M_t z_t.
$$

Differentiating the log of each path sum counts expected visits to the
orbit being varied. So each derivative is the coverage of that orbit
under exact normalisation minus its target. A small positive
$\varepsilon$ asks for strict coverage. For $d=35$ use
$(W+1/2)\log Z$ instead of the sum of logs, give every orbit its mass
as target, and allow factors to move freely on positive-score orbits.
Numerical optimisation, small corrections and rounding supplied
the integer factors. Only the factors enter the proof.
