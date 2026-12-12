# A sharp dimension threshold for large alphabets

Fix $2\le k\le n$. Write $L_t$ for the words of digit sum $t$ in
$\{0,\ldots,d\}^n$, set $m=kd+1$, and let $A$ be the union of the
ranks with sum congruent to $\lfloor nd/2\rfloor$ modulo $m$.
By [cyclic unimodality](README.md#2-rank-and-the-lym-inequality)
this is a largest single rank of the stack, after projection.

**Theorem.**

* If $n\le2k$, the middle rank is optimal for every $d\ge1$.
* If $n>2k$, for all sufficiently large $d$ a stack antichain
  beats $A$ by at least $c_{n,k}d^{n-1}$ words for a constant
  $c_{n,k}>0$. In particular the relative improvement stays bounded
  away from zero as $d$ grows with $n,k$ fixed.

An explicit sufficient condition for strict improvement is

$$
 d\ge192 n B,\qquad
 B=\left\lceil {\binom nk}^{1/(k-1)}\right\rceil.
$$

In particular $d\ge192n^3$ always suffices. The split at $n=2k$
is exact. The numerical bound on $d$ is generous. For instance
[seven coordinates](paths/family.md) already give an improvement
for every $d\ge24$ when $k=3$.

The idea is to move the lowest occupied rank of $A$ a small
fraction of the way towards the middle. The larger rank earns a
gain linear in that fraction. The dangerous words have $k$ small
digits, so their cost is of order the **$k$th power** of the fraction.
The construction works even when $A$ occupies many ranks.

## At most two blocks

For completeness, partition the coordinates into two blocks of size
at most $k$ each. Decompose each block into symmetric saturated chains.
This elementary decomposition follows by induction on the number
of coordinates. The product of a chain with the next coordinate
is a rectangle. Take the bottom row followed by the rightmost column
as a single chain, counting the corner once, and repeat on the
remaining smaller rectangle. The minimum and maximum ranks of each
chain have the same sum as those of the whole rectangle. This
preserves symmetry at every step.

In a product of one chain from each decomposition a separated family
takes at most one word from each row and each column. A middle
diagonal contains as many words as the shorter side. Every such
rectangle has the same rank midpoint $nd/2$, so a global middle
rank attains the sum of the bounds. It is the only rank of its
residue since the distance to either endpoint is at most $kd$.
This is the two-block argument of the paper.

## The family above the threshold

Suppose $n>2k$ and $d\ge192 n B$. Put

$$
 q=\left\lceil\frac n{2k}\right\rceil-1,\qquad
 r=\lfloor nd/2\rfloor-qm,\qquad
 h=\left\lfloor\frac r{64nB}\right\rfloor,\qquad s=r+h.
$$

We have $q\ge1$ and $1/2\le n/2-qk\le k$.
In particular $d/3\le r\le kd<m$, since flooring and subtracting
$q$ lose at most $n$ from $(n/2-qk)d$. Thus $r$ is the lowest rank
of $A$ and $h\ge1$. Also $q\ge n/(4k)$, giving $r\le nd/4$.
We will use $h<d/4$ and
$s\le\min(3nd/10,(n-k)d/2)$, the latter following from
$r\le(n/2-k)d$ and $r\le nd/4$.

Replace $L_r$ by

$$
 C=\{x\in L_s:\text{ the sum of the } k
                    \text{ smallest digits of }x\text{ is at least } h\}.
$$

Keep the original copy numbers, putting $C$ in the copy formerly
occupied by $L_r$. These number the ranks $r+jm$ by $-j$ up to
translation. The span is at most $\lfloor nd/m\rfloor<n/k$.
A comparison from rank $r+jm$ to $x\in C$ could use at most
$jk$ drops. Their total is at most $jkd-h$, by padding the set
to $jk$ positions and using the defining condition of $C$.
Such padding is possible since $jm\le nd$.
The required net drop is $jm-h=jkd+j-h$, strictly larger.
This proves the stack claim, hence separation.

## Counting with explicit constants

Let $N_j(t)$ count words of length $j$ and sum $t$ with digit cap
$d$, including the convention of zero outside the range.
These numbers are symmetric and nondecreasing up to the middle,
also immediate from the symmetric chains above.

First, consecutive layers satisfy
$tN_j(t)\le(t+j-1)N_j(t-1)$. Count decreases of one coordinate
with weight its old value. From a word of sum $t-1$, its reverse
increases have total weight at most $t-1+j$. Consequently, for
$0\le l\le t/(2j)$ and $t>0$ in the rank range,

$$
 \frac{N_j(t-l)}{N_j(t)}
 \ge \frac{\binom{t-l+j-1}{j-1}}{\binom{t+j-1}{j-1}}
 =\prod_{i=1}^{j-1}\left(1-\frac l{t+i}\right)
 \ge 1-\frac{(j-1)l}{t}\ge\frac12.                 \tag{1}
$$

For $r<t\le s$, the distribution of the first digit of a uniform
word of sum $t$ has probabilities $p_i=N_{n-1}(t-i)/N_n(t)$
decreasing weakly in $i$. Its mean is $t/n$. Therefore

$$
 t/n\ge p_d\, d(d+1)/2\ge (p_d/p_0)d/2,
$$

using $p_0\ge1/(d+1)$. Subtract consecutive convolutions to get

$$
\begin{aligned}
 N_n(t)-N_n(t-1)
  &=N_{n-1}(t)-N_{n-1}(t-d-1)\\
  &\ge(1-2t/(nd))N_{n-1}(t)\\
  &\ge \tfrac18 N_{n-1}(s).
\end{aligned}
$$

The last line uses (1) with $l=s-t\le h$ and $s\le3nd/10$.
The gross gain is at least $hN_{n-1}(s)/8$.

For each $n-k\le j\le n-2$, sum (1) for
$0\le l\le\lfloor s/(2j)\rfloor\le d$ in the convolution
for $N_{j+1}(s)$. This yields
$N_{j+1}(s)\ge sN_j(s)/(4j)$ and hence

$$
 N_{n-k}(s)\le(4n/s)^{k-1}N_{n-1}(s).
$$

Each deleted word of $L_s$ has a set of $k$ digits with sum below
$h$. There are at most $h^k$ choices of their values per set.
The remaining digits have at most $N_{n-k}(s)$ possibilities by
unimodality. The total loss is thus at most

$$
 hN_{n-1}(s)\binom nk (4nh/s)^{k-1}
 \le hN_{n-1}(s)/16 .
$$

Subtracting proves $|C|-|L_r|\ge hN_{n-1}(s)/16>0$,
and $B\le n^2$ gives the simpler threshold.

Finally $h$ is of order $d$ for fixed $n,k$. The average
$s/(n-1)$ stays a positive fraction of $d$ away from both digit
bounds. Choose the first $n-2$ digits independently within
$d/(12n^2)$ of this average. The remaining digit required for
sum $s$ still lies in $[0,d]$. Thus $N_{n-1}(s)$ is at least a
positive constant times $d^{n-2}$ for large $d$. Each single stack
rank contains at most $(d+1)^{n-1}$ words since the last digit is
determined by the residue and the other digits. This proves the
asserted relative gain.

This argument separates the single-rank and stack predictions for
every fixed $n>2k$. Whether the stack optimum is always the true
maximum is a further question.
