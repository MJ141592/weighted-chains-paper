# Can an optimum be put in a stack?

[A threshold for large alphabets](proof/large-alphabets.md) separates
the original prediction from the stack conjecture. Fix $n,k$. When
$n\le2k$ the middle rank always works. For $n>2k$ a stack beats the
best single rank by a positive fraction for all sufficiently large $d$.

The [seven-coordinate rule](proof/paths/family.md) gives all maximizers
on nine ranks for $k=3$ and every $d\ge24$. In the unrestricted cube
the [path proofs](proof/paths/README.md) classify **every** maximum
family for $(n,k)=(7,3)$ with $d=23,24,26,28$. All lift. At $d=28$
there are $3^{168}$ maximizers. For $d\ge41$ a further rank already
improves on the nine-rank construction.

[Four letters and separation twelve](proof/paths/column.md) settles
the stack in **every dimension**. Only the central residues maximize.
The same upper bound and equality statement hold for separated families
on any three consecutive residues, including ones that fail the cycle
test. The [unrestricted proof](proof/paths/four.md) settles 67 pairs
with $71\le n\le90$. The [score criterion](proof/paths/criterion.md)
gives an equivalent test for a strict path cover in any dimension.

The [three-page cycle formulation](../../../output/pdf/cycle-formulation.pdf)
shows why separation tests cycles of length two and lifting tests cycles
of every length. It gives the shortest-path construction, two worked
examples and the minimum-cost permutation formula for the stack width.
The [deletion formula](proof/obstructions.md) measures the loss from
longer cycles and constructs arbitrarily long minimal obstructions
already for $n=5,k=2$.

The [all-dimensions proof](proof/dimensions/README.md) settles the stack
conjecture for $d=4$ and $2\le k\le5$, $d=5$ and $k=2$, and $d=6$
and $2\le k\le3$. It also classifies all maximum families in those cases.
The [three-residue theorem](proof/three-residues.md) handles the three
central residues under a matching condition, verified in 43 cubes.
In 20 of those restricted problems the optimum beats every single rank.

The [illustrated note](../../../output/pdf/stack-conjecture.pdf) explains the
conjecture, the exact lift criterion and the LYM obstruction.
The [rank band theorem](proof/bands.md) proves equality of the two
maxima on a middle rank and two outer bands for $n=2k+1$.
The [proof and certificates](proof/README.md) settle the unrestricted
problem for $(n,k)=(5,2)$ and $d=35,36,56$. In all three cubes, a
largest antichain in the stack beats every single rank. The general
equivalence remains open. The manuscript is unchanged.

Take $h=\lceil n/k\rceil$ copies of $P=\{0,\ldots,d\}^n$ and order them by

$$
(x,i)\preceq (y,j) \iff i\le j\quad\text{and}\quad
\#\{a:x_a>y_a\}\le k(j-i),\qquad 0\le i,j<h.
$$

**Conjecture.** Erasing copy numbers from a largest antichain gives a
largest $k$-separated family, for all $2\le k\le n$ and $d\ge1$.
Projection always gives a separated family of the same size. The
conjectural direction is that some maximum family admits such an assignment
of copy numbers. This makes a specific prediction for every triple, without
a uniqueness claim.

## What the stack looks like

For $n=6$, $k=2$, $d=1$, draw three copies of the Boolean cube, numbered
from bottom to top. Each contains all 64 binary words. For instance,
there are three separate points labelled $111000$, one in each copy.

To compare two points, read from the lower copy to the higher one and
count the positions that go **down**. Staying in one copy allows no drops.
Going up one copy allows two drops, and going up two copies allows four.
Any number of positions may go up. For larger alphabets even a drop from
$d$ to zero counts only once.

Here is a largest antichain in this example. The table shows only the
points we choose in each copy.

| Copy | Chosen words | Count |
|---|---|---:|
| 2 (top) | `000000` | 1 |
| 1 | All words with three ones, such as `111000` | 20 |
| 0 (bottom) | `111111` | 1 |

Why does the all-ones word go at the bottom? From `111111` in copy 0
to `111000` in copy 1, three positions drop. That exceeds the allowance
of two, so the pair is incomparable. In contrast, `111100` in copy 1
would be comparable with `111111` in copy 0, since only two positions
drop. Between copies 0 and 2 the chosen words have six drops, exceeding
four. Within copy 1, distinct words with three ones are incomparable.

Erase the copy numbers. The 22 words left are exactly the paper's ranks
0, 3 and 6. They all had the same value of $|x|+3i$ in the stack.
The conjecture allows the largest antichain to use several such values,
as happens in the five-dimensional example in the note.

Why stop at $\lceil n/k\rceil$ copies? Two copies that far apart would
allow at least $n$ drops. Every point of the lower copy would then be
below every point of the higher one. Any antichain in a taller stack
therefore fits into this many consecutive copies.

## Background

The starting points were the paper and two files in the local Git history,
`2e5e40e:notes/extension-research/equal-sided-counterexample.md` and
`a941d39:notes/extension-research/d3-increasing-heights.tex`. The second
uses a circulation to optimise increasing heights. The stack gives a
direct antichain interpretation of that optimisation for arbitrary $d$.
The new assertion is that this restricted optimum is already globally sharp.

## Running the checks

For the unrestricted proofs see the
[five-coordinate checks](proof/README.md#running-the-proof) and
[seven-coordinate and four-letter checks](proof/paths/README.md#run-the-checks).
The following scripts reproduce the predictions and earlier tests.

From this directory, with [uv](https://docs.astral.sh/uv/) installed, run

```sh
uv run predict.py 5 2 36
uv run predict.py 5 2 56
uv run middle.py
uv run challenge.py
uv run challenge.py --wide
```

Arguments to the predictor are $n,k,d$, in that order. Add `--list` to
print the copy number and sorted digits of each selected type. Include all
permutations of each output word. The $d=56$ prediction uses about 5 GB of
memory and takes several minutes on the test machine. The wide tests can
also take several minutes. The scripts were tested with Python 3.13, NumPy
2.5.5, OR-Tools 9.15 and SciPy 1.18.1. Run with assertions enabled.
The predictor checks the size limits of the flow library. The chain checks
bound the integer arithmetic needed by their sparse matrix operations.

To rebuild the cycle note from the repository root, run the following
command with uv and pdfLaTeX installed. The script draws the cycle with
ReportLab and typesets [the source](cycle-formulation.tex) with pdfLaTeX.

```sh
uv run notes/extension-research/lift/build_cycles.py
```

To rebuild the illustrated conjecture note, run

```sh
mkdir -p .context/tmp/lift
latexmk -pdf -outdir=.context/tmp/lift notes/extension-research/lift/conjecture.tex
cp .context/tmp/lift/conjecture.pdf output/pdf/stack-conjecture.pdf
```

## Why this is an ordinary antichain problem

Let $u_a(x)=\#\{b:x_b\ge a\}$ for $1\le a\le d$. For each sorted word
and copy form the point

$$
(i,u_1(x)+ki,\ldots,u_d(x)+ki)
$$

with weight $n!/\prod_{a=0}^d m_a(x)!$, where $m_a$ counts the digits equal
to $a$. Use coordinatewise order. Two such points are ordered exactly when
some representatives of their types are ordered in the stack. Indeed,
discarding the $k(j-i)$ largest digits from the first word leaves threshold
counts bounded by the second word's counts precisely in this case. Pair the
remaining digits in decreasing order with the largest digits of the second
word. Discard all digits if the allowance is at least $n$.

The heaviest antichain of these points has exactly the width of the labelled
stack. To see this, take any labelled antichain, and at each point record the
fraction of its permutations that were chosen. These fractions sum to at
most one on any chain. A whole chain has simultaneous representatives,
since a common permutation can align the next comparison with the current
word. Averaging its translates proves the inequality. Let $H(v)$ be the
maximum sum of fractions on a chain ending at $v$. Assign $v$ the interval
$(H(v)-f(v),H(v)]$ where $f(v)$ is its fraction. Comparable points have
disjoint intervals in $[0,1]$. The points covering a uniform random threshold
give an antichain of expected weight equal to the original size. Conversely,
selecting all permutations of a type antichain gives a labelled antichain.

### The smaller network used by the predictor

There is no need to materialise all the copies. On sorted words, put a
cost-zero edge for raising one digit by one, and a cost-one edge for
resetting $k$ digits equal to $d$ to zero. The minimum path cost
$\delta(x,y)$ counts the minimum number of copy changes. Each reset
can discard up to $k$ digits by first raising them to $d$ and then
increasing their replacements from zero. Equivalently, after $r$ resets
one can remove the $rk$ largest digits, padding with zeros. This and the
threshold test above show that $(x,i)\preceq(y,j)$ precisely when
$i\le j$ and $\delta(x,y)\le j-i$.

Give each word $x$ integer values $b_x\le a_x$ and impose
$a_x\le b_y+c$ on every edge $x\to y$ of cost $c$. Maximise the sum of
$w_x(a_x-b_x)$ over types. Each type lies on a closed walk with one reset
(raise $k$ coordinates to $d$, reset, then restore). Thus $a_x-b_x$ is
zero or one.

* Pick the types with difference one. Use copy $A-a_x$ for a picked type,
  where $A$ is the greatest picked $a_x$. A nonempty path from a picked
  $x$ to a picked $y$ gives $a_x\le a_y-1+\delta(x,y)$ when the path is
  shortest and $x\ne y$. This excludes comparability and bounds the copy
  numbers by $h-1$, since $\delta\le h$.
* Conversely, given a type antichain with copy indices $i_x$, set
  $a_v=\min_x(-i_x+\delta(x,v))$ over its members and lower $b_v$ from
  $a_v$ by one on selected types. At a selected $v$, the term from $v$
  is $-i_v$ and every other term is strictly larger, by incomparability.
  Every nonempty return path costs at least one. These two facts give the
  extra unit of slack needed on edges into selected vertices. Ordinary
  shortest-path inequalities suffice elsewhere.

The initial values in `predict.py` select the paper's lower central
residue. To improve them, consider increasing any subset of the variables
by one. On a tight inequality $u\le v+c$, increasing $u$ forces increasing
$v$. These implications are the infinite-capacity arcs of a cut network.
Add a source arc of capacity $w_x$ to each $a_x$ and a sink arc of the
same capacity from each $b_x$. The gain of a closed set is total weight
minus its cut capacity. Integral strict gains terminate. If the maximum
gain is zero, every feasible change, of any magnitude, has nonpositive
gain. Indeed its differences are nondecreasing along the tight arcs, so
each upper level set is closed. Sum their gains, ignoring a common
translation, which has zero gain. Thus a terminating cut proves optimality
in the stack.

## Independent attempts to beat it

A chain in a fixed $k$-face meets any separated family at most once.
For a chain of sorted active digits and fixed exterior, uniformly permute
the coordinates of the whole chain. Each visit to a type is uniform on
that type. A cover of type $x$ by at least $w_x$ visits therefore covers
every individual word by at least one. This argument also applies when
the group includes global reflection, with the size of the joint orbit as
weight. **The competitor need not be symmetric or admit a lift.**

### Keeping the entire middle

In five dimensions with $k=2$, fix middle rank $c=\lceil5d/2\rceil$.
Put $s=c-2d-1$. The possible lower words are exactly those whose three
largest digits have sum at most $s$. Filling the other two positions to
$d$ tests whether rank $c$ is reachable. Use $5d-c-2d-1$ for the reflected
upper tail. The tails cannot conflict with one another in these examples.

In `middle.py`, freeze a triple and route nonnegative flow through sorted
active pairs, stepping up one unit at a time. Each path gives one legal
chain. A linear programme suggests arc weights. Scale by $10^7$ and round
to integers. At each vertex start or end enough paths to repair any flow
imbalance. Count only the original incoming flow for coverage and add
singletons for any remaining deficits. The resulting total, divided by
$10^7$, is an upper bound. Since the answer is integral, a surplus below
one certifies the stated bound.

| $s$ | Best lower tail | Surplus of a checked cover |
|---:|---:|---:|
| 16 | 4,845 | $679/10^7$ |
| 17 | 5,995 | $815/10^7$ |
| 27 | 32,490 | $6435/10^7$ |

For $s=16$ take the whole layer. For $s=17,27$, write the sorted digits as
$a\le b\le c'\le e\le f$. Keep rank $s$ words with $c'=0$ or $f\ge s-5$.
Add rank $s+1$ words with $b\ge1$, $a+b+c'\ge2$ and $f\le s-6$.
They are allowed because $a+b\ge1$, and incomparable with the retained
words because a single increment cannot take three zeros to sum two or
reduce a large digit. These choices attain the three upper bounds.

For the larger construction replace $s+1$ by $s+2$ and the threshold two
by three. Now remove middle words with $e=f=d$, $a\ge2$ and $c'\le s-6$,
as explained in the note. Use both sides for even $d$. For $d=35$ keep
the original opposite tail, the reflection of rank 16. The lower central
choice is the reflection of this construction.

### Freely changing all words on specified ranks

`challenge.py` checks ten whole cubes and a collection of restricted
problems. In a restricted test let $s$ and $t$ be the two original outer
ranks measured from their nearer endpoints, and use intervals extending
a specified number of steps inwards and outwards from them, plus the
chosen central interval. The script prints the actual ranks. In these
tests the endpoints of the intervals can be occupied arbitrarily.

For the lower bound the script chooses an antichain on each side, paying
for any middle points made comparable in the stack. This is another
ordinary cut. Choosing a word for a down-set forces its immediate
predecessors into the strict interior, and maximal elements earn their
orbit sizes. A middle word $y$ can reach a selected lower type in one copy
change exactly when the type formed by zeroing its $k$ largest digits
belongs to that down-set. This is the charge in the cut. The two chosen
tails are checked to be strictly separated in every coordinate.

For the upper bound the script lists chains in each face restricted to the
allowed ranks. It searches for a cover using chains that hit the candidate,
including singleton chains. Its incidence matrix counts multiplicity, even
when reflection identifies two entries of a chain. As in the middle test,
integer rounding and singleton repairs yield a verified upper bound. A
failed cover search alone would say nothing about optimality. The file
checks against the actual candidate size and prints the rational surplus.

In a restricted problem this proves the maximum on those ranks alone.
For example, for $(7,3,23)$ the optimum on ranks 10 to 15, 80, and
145 to 150 is 97,723,269. This improves on the central residue by 245.
The ten whole-cube checks where the central residue still wins are
$(5,2)$ with $4\le d\le7$, $(6,2)$ with $4\le d\le6$, $(7,2)$ with
$4\le d\le5$, and $(7,3)$ with $d=4$.

The complete stack computations were performed separately for
$(5,2,35)$, $(5,2,36)$, $(5,2,56)$ and $(7,3,23)$. The
[five-coordinate proofs](proof/README.md) and the
[two-orientation proof](proof/paths/odd.md) now give the same optima
on the entire cubes.
