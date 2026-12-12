# How much can the cycle tests cost?

For a set $F$ let $w(F)$ be the largest size of a liftable subset.
Equivalently it is the width of the stack restricted to words in $F$.
The required number of deletions is $\tau(F)=|F|-w(F)$.

## An exact deletion formula

For a directed cycle $C$ of distinct words define its deficit by

$$
 b(C)=|C|-\sum_{x\to y\text{ in }C}\left\lceil
 \frac{\#\{j:x_j>y_j\}}{k}\right\rceil .
$$

Then

$$
 \boxed{\tau(F)=\max_{\mathcal C}\sum_{C\in\mathcal C} b(C)}
$$

over collections of **vertex-disjoint** positive-deficit cycles in
$F$, allowing the empty collection.

Indeed, the [minimum-cost permutation proof](README.md#an-alternative-formula-for-the-stack-width)
works on any ground set $F$. It uses the triangle inequality and the
bound on the number of copies, both of which still hold on the
restriction. A fixed point in that formula costs one. Subtract the
cost from $|F|$ and split the permutation into cycles. Each nontrivial
cycle contributes its deficit. A cycle of nonpositive deficit can be
replaced by fixed points, and any disjoint collection can be completed
by fixed points. This proves the formula.

In particular, one cycle of deficit $b>0$ forces at least $b$ deletions.
Alternatively, shortcut all deleted vertices by the triangle inequality.
If at least two vertices remain, their number cannot exceed the old
cycle cost. If just one remains, the old cost was at least one.

A shortest violating cycle has deficit exactly one. Removing one vertex
and shortcutting leaves cost at most the old cost, so deficit two would
give a shorter violation. Also, for two nonconsecutive vertices $x,y$
on such a cycle, the costs in the two directions sum to at least three.
The two chords split the cycle into shorter cycles. Their combined
cost must be at least the sum of their lengths, which is two more than
the original length. The original cost was one less than its length.

## There is no fixed cutoff, even in five coordinates

For **every** $\ell\ge5$ there is a separated family of $\ell$ words
in $\{0,\ldots,\ell-1\}^5$ for $k=2$ that does not lift, but every
proper subset lifts. For example at length five take these words in
the displayed order.

$$
 14334,\quad20442,\quad31123,\quad42200,\quad03011.
$$

The costs around the cycle are $1,1,1,1,0$. Every forward jump over a
word costs at least two. The only free step is the last one back to
the first, so the violation requires the whole list.

Here is the general construction. A list of the indices $1,\ldots,\ell$
specifies one coordinate of the words $x_1,\ldots,x_\ell$. Give the
first index the digit $\ell-1$, the next $\ell-2$, and so on down to
zero. Thus the cost from $x_i$ to $x_j$ is half the number of lists
putting $i$ before $j$, rounded up.

Use these first two lists.

$$
 (\ell-1,\ell-2,\ldots,2,1,\ell),
 \qquad
 (1,\ell,\ell-1,\ldots,3,2).
$$

The other three lists start in increasing order. In each, swap some
disjoint adjacent pairs. Label these three lists $A,B,C$. For the pair
$(i,i+1)$ perform the swap in the following lists.

| Pair index $i$ | Lists in which to swap |
|---|---|
| $1$ | $A,B$ |
| $2\le i\le\ell-2$ | $C$ for even $i$, $A$ for odd $i$ |
| $\ell-1$ | The two lists unused at $i=\ell-2$ |

Successive rows of swaps use disjoint sets of lists, so each list
really is a product of disjoint adjacent swaps. For a consecutive
pair exactly two of the five lists put $i$ first. For the first and
last pairs there is one such list among the first two and one among
the last three. For internal pairs both come from the last three.

For nonconsecutive $i<j$, the last three lists put $i$ first, and
at least one of the first two puts $j$ first unless $(i,j)=(1,\ell)$.
That exceptional pair has $1$ first in all five lists.

Consequently only $x_\ell<x_1$ is comparable, with all five digits
different. This proves separation. A violating cycle must use the
only cost-zero edge $x_\ell\to x_1$ and pay exactly one at each
other step. From $x_1$ to $x_\ell$ no cost-one edge can increase the
index by more than one. Thus every index must be visited, and the
consecutive edges do give a violation. This proves the claim.

The same construction works for every $k\ge2$ in $n\ge k+3$
coordinates by appending $k-2$ copies of the increasing index list
and then any constant coordinates. The forward consecutive pairs
then have $k$ drops and all forward jumps have more than $k$.

## What is still missing

For the whole cube $P$, the conjecture is equivalent to

$$
 \tau(F)\le w(P)-w(F)
 \quad\text{for every separated }F.
$$

The formula above measures the left side exactly. It does not show
that there is enough room in the whole stack to recover those
deletions. The examples rule out a proof that replaces all cycle
tests by tests of bounded length on the given family. They give no
counterexample to the conjecture about maximum size.
