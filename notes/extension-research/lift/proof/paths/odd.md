# Two orientations, each with 42 independent choices

**Theorem.** For $(n,k,d)=(7,3,23)$ the maximum size of a separated
family is **97,723,269**, with exactly $2\cdot3^{42}$ maximizers on
labelled coordinates. Every maximizer lifts to a stack antichain. The
largest single rank has 97,723,024 words. The gain is 245.

The bound here allows all ranks. The [integer checks](README.md) prove
a strict covering inequality and a connectivity assertion. The rest
of the proof explains the construction and how to read equality.

## The two orientations

Take the [25-letter construction](seven.md), with the following changes.

* Keep the low words of ranks 11 and 13. On rank **81** keep every
  word except $H$, where $H$ now has three 23s in place of the
  three 24s. There is just this one set of holes.
* On the high side take the whole rank **151**, the reflection of
  rank 10 by $a\mapsto23-a$.

This gives the following total.

$$
 3,969+10,577+(97,702,640-1,925)+8,008=97,723,269.
$$

As before there are 42 groups, one for each ordered placement of
4 and 5, on the low side only. Use exactly the same six sets and
three choices as in [the table](seven.md#how-to-build-all-of-them),
replacing the three 24s of $X_3$ by 23s. In particular $X_3$ lies
on rank 81. The common part $C_+$ is obtained by removing all the
groups. Its size is 97,721,799. Call this the plus orientation.
Reflect the entire construction to obtain the minus orientation,
with common part $C_-$. The two common parts are disjoint.

These are stack antichains with copies $2,1,0$ for low, middle,
high. The sum gap between rank 151 and rank 81 is 70 and the gap
from rank 81 down to rank 11 is 70. Both exceed $3\cdot23$.
Going from 81 to 13 with three drops again forces precisely the
three moves $23,23,23\to0,0,1$. Rank 12 has at most two zeros in
the construction, so cannot be reached with three drops either.
All low digits are at most 11 and all high digits at least 13.
The remaining comparisons within the low side and the local
bound of 35 with three equality cases per group are exactly the
arguments of [the even case](seven.md).

## Three pairs of types

For each of the indicated sorted four-tuples $u$, pair words by
keeping these four positions fixed and changing just the other three.

| $u$ | Member of $C_-$ | Additional word |
|:---|:---|:---|
| $1,3,3,3$ | $(u,0,0,0)$ | $(u,23,23,23)$ |
| $2,2,3,3$ | $(u,0,0,0)$ | $(u,23,23,23)$ |
| $2,3,3,3$ | $(u,23,23,23)$ | $(u,0,0,0)$ |

Include the reflected pairs on the plus side. The pairing is
one-to-one since none of the four displayed digits can be confused
with an endpoint. Call all other common words **ordinary**.
The additional words need special treatment because the cover will
give them exactly one unit of weight as well.

**Why these pairs are forced.** In any cover by full paths of total
weight equal to the construction size, each positive path must hit
both orientations. Every member of either construction must have
coverage one. These facts follow just by summing coverage over each
construction.

In the first two rows, a path through the additional word of rank
79 cannot hit the plus construction at rank 81. Adding two units
to its four interior digits always lands in $H$. Indeed the largest
digit among the four starts at three and the largest two sum to at
most six. The path must therefore reach rank 11 or 13 below it.
For a drop of at least 66 all three moving positions must be the
three 23s. So this path starts at the paired rank-10 word. As the
latter has coverage one, both receive exactly one and every positive
path through either visits both.

In the third row a path through the additional rank-11 word must
meet the minus construction at rank 10 or 80. Any rank-10
predecessor is one of the first two rows. We have just proved that
positive paths through such a predecessor move only its three
zeros, so cannot make the required increase of an interior digit.
This leaves rank 80, exactly 69 steps above rank 11. The whole path
is needed, with the three zeros raised to 23, forcing this pair too.
Reflection gives the other three pairs. Thus a sharp full-path cover
can have tight words that lie in **no** maximizing family, as the
classification below shows.

## What the certificate proves

Use full paths, now with 70 sites, again averaged over permutations
and reflection. On each side give a label to each type in $C_\pm$,
with budget its number of permutations on that side. Add four labels
for the four rows of the budget table in [the even case](seven.md#why-no-other-words-fit-at-equality).
The budgets on **one** side are $210,210,210,840$. Each side therefore
has total budget 97,723,269.

Each weighted path bears one label per side. A common label requires
a visit to that type. A group label requires all visits in the
corresponding row, including $Z$ when specified. It always goes
with an ordinary common label on the other side. A path through
either member of a displayed pair must use the two members as its
endpoints. Such paths use the common member as their label on that
side.

The verifier proves that the budgets are met exactly and coverage is
strictly above one on all 978,931 orbits outside the common words,
group words and additional words. The budgets cover common words once
by symmetry. They cover every additional word by the pairing, and the
incidence totals of the four group labels cover every group word as
before. Thus the weighted intersection bound gives the claimed
maximum. Every maximum family must avoid the strictly covered orbits
and hit every positive path exactly once.

## Why the orientation is forced

Consider links between ordinary common words on opposite sides that
occur together in a positive path. Such a path has no other word
available to a maximum family. Indeed every common or group word
belongs to some construction on its own side, so cannot occur with
another common word of that side. An additional word would require
a paired endpoint, excluded here. Consequently the indicators at
the ends of each ordinary link sum to one.

The [verifier](odd.py) checks that the graph of ordinary types with
reflection identified is connected on 38,957 vertices. The balanced
type $(11,11,11,11,12,12,12)$ of rank 80 has a link to its reflection
of rank 81. Every comparable pair of these two types is a permutation
of every other, since they differ by just one increment. We can thus
exchange any 11 and 12 in the lower word by following a link up and
another down. This connects all labelled words of both balanced
types. Now follow the connected type graph out from that vertex.
As soon as both orientations of one type and all their permutations
are connected, so are all words of every adjacent type, by the same
permutation and reflection symmetries. This proves connectivity on
labelled words. The graph is bipartite with sides $C_-,C_+$, so a
maximum family selects all ordinary words of exactly one side.

Suppose it selects the minus side. The other case follows by
reflection.

1. Every plus group word occurs on a positive path with an ordinary
   minus word, so is unavailable. Both members of every reflected
   pair are unavailable too. In fact for each **unreflected** pair
   the two words have a common ordinary plus neighbour of rank 13.
   Use the same four digits $u$ and complete them by $1,1,1$ in
   the first two rows or by $0,1,1$ in the last. Reflect this
   comparison to exclude the reflected pairs.
2. In each of the first two rows the additional word of rank 79
   conflicts with an ordinary minus word of rank 80. Just increase
   a 3 to a 4. The rank-10 member must therefore be chosen. Every
   such member lies on a positive path, with its partner and an
   ordinary plus word. The latter two are excluded, and all other
   visits on this path are strictly covered. Indeed the plus label
   on a path starting at rank 10 is ordinary, since its last rank
   is 79 and group labels were excluded for paired paths.
3. In the last row the additional word of rank 11 is above a chosen
   rank-10 word from the first row. Hence it is also excluded.

Only members of $C_-$ and the minus groups remain. Each group can
supply at most 35 words. Reaching the bound therefore requires all
of $C_-$ and one of the three equality choices in every minus group.
This proves the count.

## How the two-sided certificate works

[odd.cpp](odd.cpp) uses the same sorted triples and frozen four-tuples
as [the even verifier](seven.md#verifying-the-strict-inequality).
The first part of [the file](odd.txt.gz) again gives the three arc
weights per triple in units of $2^{-40}$. Next come the number of
vertex overrides and the triples $(h,v,e)$ setting the factor at
index $h$ to $v2^e$. At the end of the orbit list append the four
group labels in budget-table order. A group visit uses its label's
factor at the earlier of the required $X,Y$ visits. The other
special visits have weight one. Initial weights are again the masses
of the frozen types under permutation and reflection.

For a common label on each side, loop over possible ranks of the
plus and minus visits in the window and allow only common words
there. For group paths, impose the $X,Y$ visits and any required
$Z$ as in the even case, and require an ordinary common word at the
opposite rank. All paired types are deleted internally in the first
calculation and entirely in the second. At an endpoint such a type
forces its partner at the other end, since exactly the three free
digits are zero or 23 there and the four digits in $u$ are interior.
No ordered path needs to be represented uniquely.

The prefix and suffix formulas of [the four-letter proof](four.md)
give lower bounds on outside coverage and upper bounds on the mass
of each **unordered** pair of labels, identifying reflected labels.
For adjacent visits we sum over the intervening arc. Otherwise fix
the earlier triple and sum the visits to the later label. The checker
proves a surplus of at least one part in 100,000 outside. Because
zero is preserved exactly when rounding upwards, the positive
upper bounds identify precisely the links realised by paths.

It remains to fill both sets of budgets, using only those links.
Each path is averaged with its reflection, so an unordered link
of mass $w$ between distinct labels $i,j$ contributes $w/2$ to
each directed link $i\to j$ and $j\to i$ from plus to minus.
A loop contributes $w$ to $i\to i$. Work with doubled budgets.
Round each unordered upper bound up to a multiple of $2^{-64}$.
Subtract it at both ends, twice at a loop. The remaining capacities
are nonnegative. The Python check fills them by exact bipartite
flow on the directed links. Average the flow with its transpose
to maintain symmetry. The resulting directed masses, after dividing
by two, dominate the actual path masses and meet the budgets exactly.
Realise the increases by scaling **whole paths** already present on
each link. This preserves paired visits, all positive links and the
strict inequalities outside.
