# Exactly three choices, 84 times

**Theorem.** In $\{0,\ldots,24\}^7$ with $k=3$, the maximum size of a
separated family is **124,878,517**. There are exactly $3^{84}$ maximum
families on labelled coordinates. **Every one lifts** to an antichain in
the [stack](../../README.md). The best single stack rank has 124,878,027
words, a shortfall of 490.

This is an unrestricted result. The construction and equality argument
below are by hand. An integer computation gives one strict covering
inequality for each of 1,290,533 orbits. The [instructions](README.md)
reproduce this part in a few seconds.

## How to build one

The rank of a word is its digit sum. Write its digits in increasing
order $x_1\le\cdots\le x_7$ to test the following rules, then include
**all permutations**. Reflection replaces every digit $a$ by $24-a$.

| Rank | Rule | Number |
|---:|:---|---:|
| 11 | $x_7>5$ or $x_6+x_7>8$ | 3,969 |
| 13 | $x_3>0$, $x_7\le5$ and $x_6+x_7\le8$ | 10,577 |
| 84 | Keep everything except $H$ and its reflection | 124,849,425 |
| 155, 157 | Reflect the first two rows | 14,546 |

Here $H$ consists of words whose sorted digits are

$$
(u_1,u_2,u_3,u_4,24,24,24),\qquad
\sum u_i=12,\quad u_1>0,\quad u_4\le5,\quad u_3+u_4\le8.
$$

There are 1,925 of them. The counts can be obtained by summing the
multinomial coefficients of the indicated sorted words.

Put the low words in copy 2, the middle words in copy 1 and the high
words in copy 0. Along a comparison inside a copy, the largest digit
and the sum of the two largest digits can only increase. This rules
out a comparison from rank 11 to rank 13. From high to low, all
seven positions drop, more than the allowance of six.

From the middle to rank 11 the sum drops by 73, more than three
positions can supply. To reach rank 13 it drops by 71. The target
has at most two zeros, so the three largest possible drops sum to
at most $24+24+23=71$. Equality forces the three moves
$24,24,24\to0,0,1$ with every other digit unchanged. The starting
word lies in $H$, already removed. Reflection deals with the other
side. This proves the stack claim for the displayed family. In
particular it is separated, since a comparable pair differing in at
most three coordinates would be comparable in some direction in
the stack, whatever the copy numbers.

## How to build all of them

Choose the position of a 4 and then that of a 5. This gives 42 choices.
Hold those digits fixed. The following strings specify the remaining
**five** positions in any order.

| Set | Remaining digits | Rank | Size per choice |
|:---|:---|---:|---:|
| $X_1$ | $0,0,0,0,2$ | 11 | 5 |
| $X_2$ | $0,0,0,1,1$ | 11 | 10 |
| $Z$ | $0,0,1,1,1$ | 12 | 10 |
| $Y_1$ | $0,0,1,1,2$ | 13 | 30 |
| $Y_2$ | $0,1,1,1,1$ | 13 | 5 |
| $X_3$ | $1,2,24,24,24$ | 84 | 20 |

Repeat after reflection, giving 84 disjoint groups. Delete from the
displayed family all $X_1,X_2,X_3$ in all groups, leaving a common
part $C$ of size 124,875,577. In each group independently choose
**one row** of this table and take all 35 words in that row.

| Choice | Sets to include |
|:---|:---|
| Original | $X_1,X_2,X_3$ |
| Intermediate | $X_1,Z,X_3$ |
| Raised | $Y_1,Y_2$ |

Use the same copy numbers as before, with rank 12 in copy 2 and its
reflection in copy 0. Here is why the groups really are independent.

* A retained rank-11 word below a new rank-12 or rank-13 word has
  largest digit at most five and largest two summing to at least
  nine. Thus the 4 and 5 are forced in the same positions. Its five
  remaining digits sum to two, giving $X_1$ or $X_2$ in this group.
  Only $X_2$ can be below $Z$.
* A rank-13 word above $Z$ would also have two largest digits summing
  to at least nine. Among the available words of that rank only the
  new $Y$ words qualify, again in the same group.
* The middle cannot reach $Z$ with three drops since 72 would be
  needed and $Z$ has only two zeros. To reach a new $Y$ word needs
  the same three moves as before. This is possible only for $Y_1$,
  from $X_3$ in that very group.

Reflection and the seven strict drops between the outer parts finish
the check. This already gives $3^{84}$ different stack antichains of
the claimed size.

## Why no other words fit at equality

A **path** fixes four coordinates and raises the remaining three from
all zeros to all 24s by unit steps. A separated family meets it at most
once. Write $U$ for $C$ together with all six sets in every group.

We put weights on paths and average each over coordinate permutations
and reflection. The total weight is $|C|+84\cdot35$. Each word of
$U$ receives weight at least one and each word outside $U$ receives
weight **strictly greater** than one. Thus for every separated $F$,

$$
 |F|\le\sum_{x\in F}\operatorname{coverage}(x)
     =\sum_P w(P)|F\cap P|\le |C|+84\cdot35.
$$

Any family reaching the bound lies inside $U$. Here is the allocation
of path weights that makes this possible.

* For each orbit in $C$, take paths through that orbit with total weight
  equal to its size. This covers its words by symmetry.
* For the remaining four classes, take paths through the listed sets.
  The table gives **total** budgets across all groups.

| Required visits, in either direction | Budget |
|:---|---:|
| $X_1,Y_1$ | 420 |
| $X_2,Z,Y_1$ | 420 |
| $X_2,Z,Y_2$ | 420 |
| $X_3,Y_1$ | 1,680 |

The budgets incident with any of the six sets sum to 84 times the
size in a group. Each set across all groups is a single orbit. This
proves the required coverage on $U$ for **any** distribution within
the classes, provided we average by the symmetries. The remaining
issue is covering all the other words at the same time. The certificate
below does that.

## Why no other choices fit inside a group

Write $I(x)$ for the membership indicator of a word in a competing
family. Within one group, consider **every** comparable pair or
triple in each row of the budget table, ordered by rank. The first
three rows change at most two positions. In the last row we use the
comparisons changing exactly three positions. Each such pair or
triple has indicator sum at most one. Give each row total weight
equal to its budget divided by 84, split uniformly among all these
pairs or triples. Every row is nonempty. Permutations of the five
positions act transitively on each individual set. Hence each word
has total weight one, proving the bound 35 for a group. Equality
forces **every** indicated inequality to be tight. This local argument
is independent of which paths were used in the certificate.

For a two-set $S$ of the five positions let $p_S$ be the indicator
of the $X_2$ word with ones on $S$. For a three-set $T$ let $q_T$
denote the analogous $Z$ indicator. Let $a_i$ be the indicator of
the $X_1$ word with its two at $i$.

1. Every $Y_1$ word with its two at $i$ is above this $X_1$, so its
   indicator is $1-a_i$.
2. Whenever $S\subset T$ and $i\in T$, we can go from $X_2$ on
   $S$ through $Z$ on $T$ to $Y_1$ on $T$ with a two at $i$.
   Tightness gives $p_S+q_T=a_i$. Hence all $a_i$ agree, since
   any two positions belong to some $T$. Also the $p_S$ agree
   for two-sets differing by one element, hence for all two-sets.
   The $q_T$ are then constant as well.
3. Every $Y_2$ ends a triple from $X_2$ through $Z$. Its indicator
   is $1-p-q=1-a$. Every $X_3$ has a $Y_1$ neighbour, obtained
   by lowering its three 24s to $0,0,1$. Its indicator is $a$.

The binary equation $p+q=a$ has precisely the three solutions in
the choice table. Attaining the global bound requires all of $C$
and 35 words from every group. This completes the classification.

## Verifying the strict inequality

The [verifier](seven.cpp) computes the six special orbits, $C$ and
the outside from the digit rules. It also counts all words by rank
modulo 73 to check the comparison with the best single rank.

Take one sorted frozen four-tuple $z$ per reflection pair. The active
vertices are sorted triples, starting at $(0,0,0)$. At each step
increment a position with value below 24 and sort again. Tied
positions retain separate arcs. This represents genuine labelled
paths, since any chosen position in a sorted triple can be tracked
back to one of the three active digits. We may pick any realisation
and then apply the symmetries uniformly. Write $h(v)$ for the orbit
of the merged seven digits at a vertex $v$.

For common classes we mark a vertex in the specified orbit. For
each of the four special classes we run separately over possible
comparable pairs of active triples at the specified $X$ and $Y$.
Force those two visits by deleting all other vertices on their
respective local ranks. Where $Z$ is required, retain only visits to
$Z$ on the intervening rank. Mark the earlier of the pair. This
gives 17 extra restricted graphs across all frozen tuples. Each path
with its mark is a separate object, so even repeated representations
of a path are harmless.

Let $M(z)$ be the number of distinct permutations of $z$ and its
reflection together. The base weight for a marked path $P$ is

$$
 b(P)=M(z)\prod_{v\in P}p_{h(v)}\prod_{e\in P}t_e.
$$

The [data](seven.txt.gz) give the three arc factors per triple in
lexicographic order, with zero for an unavailable arc. Next come
the number of overrides and pairs of orbit index and vertex factor.
Index from zero in lexicographic order of sorted representatives,
keeping the smaller of each reflection pair. All factors in the file
are integers divided by $2^{40}$, with omitted vertex factors one.

For class $l$, sum $b(P)$ to get $B_l$. Give each marked path in
that class weight $b(P)w_l/B_l$, where $w_l$ is its class budget.
All $B_l$ are positive. In particular the computation checks this
using an upper sum in which zero remains exactly zero and every
positive input and product rounds up to a positive number.

For clarity, here is the entire path summation algorithm. Use a
forward sum $f(v)$ of prefixes including the factor at $v$ and a
backward sum $b(v)$ of suffixes also including that factor.
At the start use incoming value $M(z)$ and at the end use outgoing
value one. Everywhere else take the sum over incoming or outgoing
arcs, multiplying by $t_e$ on the corresponding arc. Denote the
outgoing sum **before** the factor at $v$ by $s(v)$.
Then $f(v)s(v)$ counts precisely the paths visiting $v$. Sum it
at the marks by class, rounding upwards to bound $B_l$.

In a second pass round down, using lower bounds on $w_l/B_l$.
Carry extra sums $f^*,b^*$ with the same recursions and zero boundary
inputs. At each mark add $f(v)$ or $b(v)$ times the corresponding
scale to the extra sum, after including the vertex factor. Let $s^*$
be the outgoing sum for $b^*$. The weighted incidence at a vertex is

$$
 f^*(v)s(v)+f(v)s^*(v).
$$

The first term places the mark at or before $v$, the second strictly
after it. Sum over every occurrence of each outside orbit. The
integer lower bounds exceed $1.00001$ times the orbit size in
**every** case. The [shared arithmetic note](README.md) explains
the rounding. No assumption about the accuracy of the optimizer
enters the bound.
