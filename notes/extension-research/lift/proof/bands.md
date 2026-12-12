# Moving obstructions into the middle rank

Here is an infinite family of cases in which the two **maximisation
problems** are equivalent. The restriction is on the available ranks.
We do not assume that the competitor lifts, that it is symmetric or that
it contains the whole middle rank.

For a concrete example let $n=5$, $k=2$ and $d=2a\ge6$. Allow all words
of ranks

$$
 a-1,\ a,\ a+1\qquad\quad 5a\qquad\quad 9a-1,\ 9a,\ 9a+1 .
$$

Start with **any** separated family on these ranks. We can remove certain
outer words, insert at least as many words of rank $5a$, and put the
result in the stack. This includes the seven ranks surrounding the
construction at $d=56$. The [certificate](README.md) goes further in
that cube by ruling out improvements from every other rank as well.

## Theorem

Let $k\ge2$, $n=2k+1$, and choose $p=1$ or $2$ with $p<k$.
Write $d=L+U$ where $L,U\ge 2p+1$, and put $r=kd+L$. Allow the
following ranks, intersected with $[0,nd]$.

| Part | Allowed word sums |
|---|---|
| Lower | $L+p-k\le \lvert x\rvert\le L+p$ |
| Middle | $\lvert x\rvert=r$ |
| Upper | $U+p-k\le nd-\lvert x\rvert\le U+p$ |

Among families using only these words, the maximum size of a
$k$-separated family equals the maximum size of a stack antichain.
In fact we can take the lower words in copy 2, the middle in copy 1 and
the upper in copy 0.

Reflection $x\mapsto\bar x=d-x$ in every coordinate swaps $L$ with $U$
and sends $r$ to $kd+U$. It also reverses the stack if we reverse the
copy numbers. We give the proof on the lower side and use this reflection
for the upper side.

## 1. Which words to move

Write $x(S)=\sum_{i\in S}x_i$. For a lower word $x$, call a $k$-set
$S$ a witness if, writing

$$
t=x(S),\qquad q=x(S^c)-L,
$$

we have $q\ge1$ or $q=t=0$. Mark every lower word having a witness, and
do the same for the reflected upper words with $U$ in place of $L$.
We will remove the marked words of the given family.

Here is why this is enough, provided the result is separated.

* Within a band the sum gap is at most $k$, so any separated family
  there is already an ordinary antichain.
* If a middle word $y$ can precede a surviving lower word $x$ in the
  stack, choose a $k$-set $S$ containing all indices with $y_i>x_i$.
  Then $kd+L=|y|\le kd+x(S^c)$. Strict inequality would give a witness.
  Equality forces $y_i=d$ on $S$ and $y_i=x_i$ elsewhere, forbidden by
  separation.
* Every surviving lower word has all digits below $L$. If one digit
  exceeds $L$, any $k$-set avoiding it witnesses the word. If one equals
  $L$, there are at most $p<k$ units among the other $2k$ digits.
  Choose $k$ zeros there. This gives a witness in either case of the
  definition. By reflection every surviving upper digit exceeds $d-U=L$.
  Hence all $2k+1$ digits drop from upper to lower, exceeding the $2k$
  allowed across two copies.

## 2. The vacant words

For each witness $S$ of a selected lower word $x$, freeze its exterior
$u=x|_{S^c}$. Consider all middle words $y$ with this exterior and

$$
 y_i=d-\beta_i \ (i\in S),\qquad \beta_i\ge0,\qquad
 \sum_{i\in S}\beta_i=q .
$$

Here $t+q=|x|-L\le p$. Every such word dominates $x$ with just $k$
changes, so it is absent from the original family. Call it a vacancy.
All its entries on $S$ are at least $d-p$, while those outside are at
most $L+p<d-p$. In particular a lower vacancy determines its group
$(S,u)$ uniquely.

**No survivor on the lower side can conflict with this vacancy.**
All lower digits are below $d-p$, so a conflicting lower word would
have to match the exterior $u$. When $q>0$ it would be marked. When
$q=0$, the original $x$ is zero throughout $S$. Any other original
word matching $u$ would violate separation with $x$.

**No survivor on the upper side can conflict with it either.**
Suppose an upper word $\bar z$ conflicts with $y$, with $z$ written
in reflected lower coordinates. Take a $k$-set $T$ containing all
changes. Then

$$
 z(T^c)=\bar y(T^c)=(kd+U)-(kd-y(T))=U+y(T).
$$

If $y(T)>0$ we have an upper witness already. Otherwise $T$ consists
of zeros of $y$ and is disjoint from $S$. On $S$ the word $z$ agrees
with $\bar y$, so $z(S)=q\le p<k$. There is a zero of $z$ in $S$.
If $z(T)=0$, then $T$ is a witness. If $z(T)>0$, swap a positive
position in $T$ for that zero in $S$. The new exterior sum exceeds
$U$, again giving a witness.

Thus we may insert **all distinct vacancies** from both sides after
removing the marked words. They are at the same rank as one another
and as the original middle words.

## 3. Counting when the two sides overlap

For fixed $(S,u)$ there is at most one marked word using this witness
when $q=0$, since its active digits are all zero. There is then one
vacancy. When $q\ge1$, the active sum is at most $p-q\le1$. Among
the zero vector and the $k$ unit vectors a separated family takes at
most $k$. There are $\binom{k+q-1}{q}\ge k$ vacancies.

Give each marked word one unit of charge. Divide it equally between
its witnesses, then divide each share equally between that group's
vacancies. The preceding count bounds the charge on any vacancy by
one from each side separately.

Suppose a vacancy occurs on both sides, with active sets $S$ below and
$T$ above. On $S$ its entries are at least $d-p$, while on $T$ they
sum to at most $p$. Thus $S$ and $T$ are disjoint. Each lower word
charging this vacancy has a zero in $T$, since it agrees with the
vacancy there and $p<k$. Swapping **any** one of the $k$ indices
in $S$ for that zero gives another witness. The exterior sum can
only increase, and if $t=q=0$ both remain zero. Hence every contributing
word has at least $k+1$ witnesses. By reflection this holds on both sides.

The total charge on a shared vacancy is at most $2/(k+1)<1$. So the
number of distinct vacancies is at least the number of words removed.
The resulting separated family lifts by Section 1. Projection proves
the other inequality. $\square$

The argument uses the rank bands twice. Their width makes each outer
part an antichain, and $p\le2$ bounds the number of marked words
competing for the same group of vacancies. It does not prove that a
maximum family on the unrestricted cube always lies in such bands.
