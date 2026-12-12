# Three central residues, including cases where one rank loses

The [two-residue argument](README.md#a-case-with-full-equivalence)
lifts every separated family on two consecutive residues. This fails
already on three. Here is a way to recover the **maximum** on three
central residues. The proof moves words, and its only computational
hypothesis is a matching between two explicitly given sets.

For example, restrict the five-dimensional cube with $k=2,d=56$ to

$$
 26,27,28\qquad 139,140,141\qquad 252,253,254.
$$

The exact maximum is **6,388,431**, beating a single stack rank by
2,050. Without the restriction the [proved maximum](README.md) is
6,390,871. So a reduction of the unrestricted problem to these three
residues would lose 2,440 words here.

## Statement

Take $k\ge2$, $n=2k+1$, $d=2a\ge6$, $m=kd+1$ and $r=na=kd+a$.
Write $P_s$ for the words of sum $s$, and reflect words by
$\bar x_i=d-x_i$. Let $z(x)$ count zeros, $e(x)$ count digits equal
to $d$, and $h(x)=n-z(x)$ count positive digits.

Allow the words with sums congruent to $r-1,r,r+1$ modulo $m$.
Equivalently, the following ranks are available.

| Lower | Middle | Upper |
|---|---|---|
| $a-2,a-1,a$ | $r-1,r,r+1$ | reflections of the lower ranks |

Define the ordinary two-level poset

$$
 Q=P_{a-1}\ \cup\ \{x\in P_a:z(x)<k\}
$$

with coordinatewise order. Subject to the matching condition below,
the maximum size of a separated family and the width of the stack
restricted to these words are both

$$
 \boxed{|P_r|+2\,\operatorname{width}(Q)}. \tag{1}
$$

The condition holds for every **even** $d$ in the following ranges,
verified by the [integer matching check](three_residues.py).

| $k$ | $n$ | Range of $d$ |
|---:|---:|---:|
| 2 | 5 | 34 through 66 |
| 3 | 7 | 6 through 30 |
| 4 | 9 | 6 through 20 |
| 5 | 11 | 6 through 14 |

In fact the formula still holds if we extend the lower band down
to $\max(0,a-k)$ and the upper band by reflection. The proof of this
extra assertion is at the end.

## The matching condition

Call a word *eligible* if $e(x)<k$ or $z(x)=0$. Require a matching
sending every word in the left column to a different word in the
right column.

| Sources | Targets |
|---|---|
| $P_{a-2}$ with $h\ge k+1$ | $P_{a-1}$ with $h\ge k+1$ |
| Eligible words in $P_{r-1}$ | Eligible words in $P_r$ with $z<k$ |

Allow unit increases, and one more kind of edge. A source in $P_{r-1}$
with $k$ digits equal to $d$ and no zeros can **reset** those $k$
digits to zero. The result lies in the first target row.

The matching is chosen on the whole displayed domain and works for
every competing family. Its existence is a sufficient condition. For
example, for $k=2,d=32$ there are 43 more sources than targets, so
this particular hypothesis cannot cover all parameters.

## The lower bound

Take all of $P_r$, a largest antichain in $Q$ and its reflection.
Use copy numbers $1,2,0$, respectively. Every word in $Q$ has all
digits strictly below $a$, so all $2k+1$ digits drop from an upper
word to a lower word. A middle word cannot exceed a lower word in only
$k$ or fewer positions. The sum gap is at least $kd$, and equality
would require a lower word of sum $a$ with at least $k$ zeros.
Reflection handles the other side. Thus this is a stack antichain.

## The upper bound

Fix any separated family $F$. We will assign its members distinct
positions in $P_r$, $Q$ and $\bar Q$, with the positions in each outer
part forming an antichain. We give the rules for the lower side and
$P_{r-1}$. Apply the reflected rules to the upper side and $P_{r+1}$.

**First keep** all selected words in $P_r$, $P_{a-1}$ and the top
level of $Q$. Next use the matching for the selected sources. The
remaining words of $P_{a-2}$ have $h\le k$. Raise the first positive
digit of each by one. This is injective since that digit stays the
first positive digit. The images still have $h\le k$, so are disjoint
from the matching targets in $P_{a-1}$.

Every as yet unassigned $y\in F\cap P_{r-1}$ has exactly $k$ digits
equal to $d$ and at least one zero. It cannot have more than $k$ top
digits since $r-1<(k+1)d$. Let $S$ be those $k$ positions, and
$u$ the word obtained by resetting them to zero. Then $|u|=a-1$
and $1\le h(u)\le k$. Assign $y$ the position in $P_r$ obtained by
raising its first positive digit **outside** $S$. Again the operation
is injective. Its image still has $k$ top digits and at least one
zero, so does not occur among the matching targets.

All assignments into $P_r$ so far from $P_{r-1}$ and $P_{r+1}$ are
unit steps. They cannot hit a retained middle word, since that would
contradict separation. Nor can two such assignments from opposite
sides meet. Their original words would be comparable and differ in
at most two positions.

**Check the positions in $P_{a-1}$.** An image of $b\in P_{a-2}$
cannot equal a retained word or lie under a retained word of $P_a$.
Otherwise $b$ was comparable to a selected word with sum gap at most
two. Now take a reset $y\mapsto u$ from $P_{r-1}$. If $u$ was
selected it would conflict with $y$. For a retained $x\in P_a$ above
$u$, the increment must be at one of the $k$ zero positions of $u$
since $z(x)<k$. But then $x$ differs from $y$ only within those
positions and lies below it. This is impossible. Thus the positions
allocated to $Q$ form an antichain.

**It remains to place the selected words $x\in P_a$ with at least
$k$ zeros.** These have $1\le h(x)\le k+1$.

* If $h(x)=1$, decrease its only positive digit by one. This position
  cannot be retained or be an image of a word from $P_{a-2}$, since
  such an original word would be below $x$ with gap at most two.
  It is outside the reset targets of the matching. No word in the
  top level of $Q$ can cover it, since that would give at most two
  positive digits. Different $x$ give distinct positions.
* If $h(x)\ge2$, choose any $k$-set $S$ of its zeros and replace those
  zeros by $d$'s. Call the result $v\in P_r$. It has exactly $k$ top
  digits and fewer than $k$ zeros. These positions are distinct as
  $x$ is recovered by resetting the top digits. No $v$ is an original
  middle selection because it conflicts with $x$. It cannot be a
  reflected position of this same construction, since those have
  $k$ zeros. Nor can a selected word of $P_{r+1}$ have been sent to
  $v$. Its reflected matching target would have $k$ zeros, which
  is forbidden, and the reflected rule for unmatched words produces
  $k$ zeros in the original coordinates, which $v$ does not have.

**Resolving a collision.** The only possible occupant of $v$ is
a selected $y\in P_{r-1}$ that was raised to $v$. If the increment
was in $S$, then $x\le y$ with changes only on $S$, impossible.
So $y$ has $d$ throughout $S$, and resetting it gives a word $u$
exactly one step below $x$.

Give $v$ to $x$ and move $y$ to $u$. To justify this exchange, note
that $u$ and $x$ have the same positive positions. For a matching
step this follows from $y$ having no zeros, and for the other rule
we explicitly increased a positive digit.

1. Nothing retained or moved up from $P_{a-2}$ can occupy $u$, by
   separation with $x$. If $h(u)=k+1$ there is just one possible
   source resetting to $u$, namely $y$, which was sent to $v$.
   If $h(u)\le k$ the matching never resets to $u$.
2. When $h(u)=k+1$ the same unique-source argument prevents two
   exchanges from using $u$. When $h(u)\le k$ the first-positive-digit
   rule determines $x$ from $u$, and we request just one position $v$
   for each $x$. Also $h(u)\ge2$, so the single-positive-digit rule
   cannot occupy $u$.
3. No retained member of $P_a$ can cover $u$. For $h(u)\le k$ the
   support would be too small. For $h(u)=k+1$ the increment would
   have to be on $S$ and would conflict with $y$, as before.

After these exchanges all the positions are distinct. The lower ones
form an antichain in $Q$, the upper ones an antichain in $\bar Q$, and
the rest lie in $P_r$. This proves (1). In particular the reassigned
family itself lifts, even when $F$ failed the cycle test. $\square$

**Wider outer bands.** Within a band of width at most $k$ a separated
family is already an ordinary antichain. Starting at each lowest rank
below $a-2$, raise the first coordinate of every selected word of
that rank by one. There is room since the sum is less than $a-2$.
The step is injective and cannot put a word below or equal to a
higher selection, by the old antichain property. Until sum $a-2$ the
gap to every middle word exceeds $kd$, including at the new rank.
Reflect on the other side. This reduces the extended bands to the
ones already proved.

## Reproducing the matching checks

From the repository root run either all the listed cases or one pair
$k,d$.

~~~sh
uv run notes/extension-research/lift/proof/three_residues.py
uv run notes/extension-research/lift/proof/three_residues.py 2 56
~~~

The network uses sorted words, each with capacity equal to its number
of labelled permutations. Arcs between types record possible steps.
A flow of weight $w$ between two types is distributed uniformly over
all the corresponding labelled edges. The coordinate permutations
act transitively on each endpoint type, so this division gives equal
marginals at every word in that type. Saturation gives a fractional
matching of labelled words. Every subset of the source must then
have at least as many neighbours as members. Hall's theorem gives the
required ordinary matching.

For $Q$ the comparable pairs are unit steps from its lower to its
upper level. A fractional matching of total mass $b$ gives the
antichain upper bound $|Q|-b$, since every matching edge has an endpoint
outside the antichain. The checker also constructs a union of whole
types with that size and verifies independence. All flow amounts,
capacities and checks are integers. No symmetry is imposed on $F$.
