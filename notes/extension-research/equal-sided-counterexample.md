# A counterexample to the equal-sided conjecture

For every $k\ge 2$, the conjectured cardinality bound fails in dimension
$n=2k+1$ for all sufficiently large $d$. This is the first possible dimension
for each $k$, since Appendix B proves the bound for $n\le 2k$.

## A five-coordinate example

Write $L_r$ for the points of coordinate sum $r$ in $\{0,\ldots,56\}^5$,
and take $k=2$. The middle rank is $140$ and the modulus is $113$, so both
proposed families equal $A=L_{27}\cup L_{140}\cup L_{253}$.

Keep the two higher layers. Replace $L_{27}$ with the set $S$ of points
of $L_{28}$ having at most one zero coordinate. Then
$B=S\cup L_{140}\cup L_{253}$ is 2-separated. Indeed, each layer is an
antichain, and a comparable pair differing in at most two coordinates
can gain at most $112$ in rank. The only gap small enough is from rank $28$
to rank $140$. Gaining exactly $112$ requires two changes from $0$ to $56$,
and no point of $S$ has two zeros.

Stars and bars gives $|L_{27}|=\binom{31}{4}=31{,}465$ and
$|L_{28}|=\binom{32}{4}=35{,}960$. Fixing two coordinates to zero leaves
$\binom{30}{2}=435$ points of rank $28$. Every omitted point has at least one
such pair, so at most $10\cdot435$ points are omitted. Consequently

$$
|B|-|A|=|S|-|L_{27}|
\;\ge\;35{,}960-4{,}350-31{,}465=145.
$$

## A family of counterexamples

Let $n=2k+1$, $t=\lfloor d/2\rfloor\ge1$, and $M=dk+1$. Denote the lower
central residue family by $A^-$. Its lower middle rank is $dk+t$, so its
lowest occupied rank is $t-1$ and its next occupied rank is $dk+t$.
Set

$$
S=\{x\in L_t:\#\{i:x_i=0\}\le1\},\qquad
B=(A^-\setminus L_{t-1})\cup S .
$$

The retained points are $k$-separated, and $S$ is an antichain. A comparison
from $S$ to a retained point must gain at least $dk$. Doing this in at most
$k$ coordinates requires exactly $k$ increases of size $d$, each starting
at zero. Since $k\ge2$, this proves separation for $B$.

Both ranks $t-1$ and $t$ lie below the coordinate cap $d+1$. Stars and bars
and Pascal's identity give

$$
|L_t|-|L_{t-1}|=\binom{t+n-2}{n-2}.
$$

On a face specified by two zeros the rank-$t$ layer has
$\binom{t+n-3}{n-3}$ points. Taking the union over pairs of coordinates
therefore gives

$$
|B|-|A^-|
\;\ge\;\binom{t+n-2}{n-2}
  -\binom n2\binom{t+n-3}{n-3}.
$$

The ratio of the two binomial coefficients involving $t$ is
$(t+n-2)/(n-2)$. The gain is positive whenever

$$
\left\lfloor\frac d2\right\rfloor
> (n-2)\left(\binom n2-1\right).
$$

Reflection gives $|A^+|=|A^-|$, so the same $B$ beats both proposed families.
For $n=5$ and $k=2$ the displayed condition holds for every $d\ge56$.
The case $d=3$ remains a separate question.

## Lean formalisation

The construction uses the paper's `Cube.KSeparated`,
`Cube.lowerResidueFinset` and `Cube.upperResidueFinset`.
In the namespace `WeightedChains.Counterexample`, `shiftedFamily_kSeparated`
proves separation, `shiftedFamily_larger` proves the general strict bound,
and `counterexample_5_56_2` certifies the gain of at least 145 over both
families. The logical negation of the proposed universal cardinality bound
is `not_general_cardinality_bound`. [Lean source](../../WeightedChains/Counterexample.lean)
