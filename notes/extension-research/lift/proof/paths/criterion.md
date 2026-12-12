# When do products of vertex weights suffice?

The numerical search in the [four-letter proof](four.md) used only
one unknown factor per word type. A priori an arbitrary distribution
on paths has vastly more freedom. The following statement shows
exactly how much this restriction costs. It also gives a dual way to
look for an obstruction.

## A criterion for the four-letter problem, valid for any digit bound

Let $2\le k\le n$, $d\ge1$, $m=kd+1$ and take the two central
residues of the digit sum modulo $m$, allowing them to coincide.
Write $B$ for the union of those residues. Types $T$ record the
counts of each digit, $M(T)$ their multinomial sizes, and $P$ runs
over full paths with $k$ moving coordinates, up to permutations.
Write $A_{TP}$ for the number of visits to type $T$. Give every
path an arbitrary base weight $b_P>0$.

The following three conditions are equivalent.

1. Some weighting gives **every full path** positive weight, coverage
   $M(T)$ on $B$, and coverage strictly greater than $M(T)$ off $B$.
2. The same is possible with weights of the form
   $w_P=b_P\prod_T p_T^{A_{TP}}$ for positive real numbers $p_T$.
3. For every real score $g(T)$ nonpositive off $B$, with nonnegative
   sum on every full path, we have
   $$\sum_T M(T)g(T)\ge0.$$
   Equality may occur only for a function constant on each residue,
   zero outside $B$ and with the residue constants summing to zero.

Any of these conditions proves optimality and classifies all
maximizers, by [the exchange and window argument](four.md#why-equality-forces-whole-ranks)
with 3 replaced by $d$. This is a criterion for the **proof method**.
A score violating condition 3 would obstruct this strict cover. It
would leave open the possibility of a different proof of optimality.

In particular each four-letter certificate implies condition 2,
even though the convenient rational proof uses a final repair by
singletons or pairs. Extend each repair object to a full path.
All its central visits are already present, so the extra visits only
increase coverage away from $B$.

## Proof

**1 implies 2.** Fix the exact vector $q=Aw$ supplied by 1.
Among all $v\ge0$ with $Av=q$, minimize

$$
 \sum_P \big(v_P\log(v_P/b_P)-v_P\big),
$$

taking $0\log0=0$. This is a compact feasible set because all
columns have the same positive sum. A minimizer is positive on
every path. Otherwise move a small distance towards the strictly
positive feasible point. The zero coordinates contribute a term
of order $t\log t$ with positive coefficient, while the others
change by $O(t)$. This decreases the objective.

The derivative therefore vanishes in all directions in the kernel
of $A$. Consequently $\log(v_P/b_P)$ as a vector lies in the row
space of $A$. Exponentiate to obtain 2. Conversely 2 implies 1
immediately. This argument works for any finite list of paths and
any additional rows recording prescribed totals. For example a row
for each class in the [seven-coordinate proof](seven.md) simply
gives a separate normalizing factor per class.

**1 implies 3.** Write $Aw=M+e$ where $e$ is zero on $B$ and
strictly positive elsewhere. Then

$$
 M\cdot g=\sum_P w_P(A^{\mathsf T} g)_P-\sum_{T\notin B}e_Tg(T)\ge0.
$$

Equality forces zero score outside $B$ and zero sum on every path.
Lift the scores to labelled words. Comparing paths that swap two
increments forces equal scores on an entire rank, by unit transfers.
Subtracting adjacent window sums gives periodicity with period $m$.
A single window gives the asserted zero sum of residue constants.

**3 implies 1.** Form a matrix $D$ from the columns of $A$ together
with the negative unit vectors at types off $B$. The desired statement
is $M=Du$ for a strictly positive vector $u$.

For completeness, a vector $v$ lies in the cone of the columns of
$D$ exactly when $v\cdot g\ge0$ for every $D^{\mathsf T} g\ge0$.
The cone is closed, since any nonnegative combination can be reduced
to linearly independent columns by subtracting a dependence up to
the first zero coefficient. There are finitely many such subsets,
each giving a closed cone. If $v$ is outside, its nearest point $a$
in the cone gives a separating vector $a-v$ by differentiating
squared distance along segments in the cone, including towards
zero and $2a$.

Restrict $g$ to the column span of $D$ and to unit length. On the
compact set $D^{\mathsf T} g\ge0$ there, condition 3 gives a strictly
positive minimum of $M\cdot g$ if the set is nonempty. Indeed every
allowed equality score annihilates all columns and so cannot be a
unit vector in their span. Also $M$ is in this span, since 3 applies
with both signs to every vector orthogonal to it. Consequently
$M-\epsilon D\mathbf1$ still satisfies all dual inequalities for
sufficiently small $\epsilon>0$, including when the compact set is
empty. Represent this vector by nonnegative coefficients and add
$\epsilon$ to every coefficient. This proves 1.

## How to search

One need never list all paths. For fixed frozen digits the smallest
path score in condition 3 is a shortest-path calculation in the graph
of active types. For condition 2 take logarithms of the factors.
The function

$$
 \Phi(x)=\sum_P b_P\exp\big((A^{\mathsf T} x)_P\big)-q\cdot x
$$

is convex. Its gradient is the coverage vector minus $q$.
The same forward and backward sums used for verification compute
these quantities. A useful search variant for the four-letter data
aims slightly below the target on the central words, allowing an
exact final repair. It updates log factors by a multiple of the
negative log of the observed coverage ratio, projects factors off
the central residues to be at least one and mixes recent iterates.
For fixed class budgets one can instead normalize within each
class before computing coverage. The base arc factors are free to
choose. None of the convergence behaviour or floating-point output
is a hypothesis of the proofs.

For $d=3$ and even $n$ the only allowed equality score in 3 is zero.
For odd $n$ the only freedom is opposite constants on the two
central residues. Thus a general proof by this route needs just
one score inequality and its equality condition. Showing it for
the remaining parameters is open.
