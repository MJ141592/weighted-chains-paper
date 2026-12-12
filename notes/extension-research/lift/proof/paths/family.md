# The seven-coordinate rule for a whole range of alphabets

Fix $n=7$, $k=3$. Pick $a,b\ge12$, put $d=a+b$ and use the alphabet
$0,\ldots,d$. The middle rank we use is $r=3d+a$. Write $|x|$ for
the sum of the digits. Call a low word **inner** if

$$
 \max x_i\le a-7,\qquad \max_{i\ne j}(x_i+x_j)\le a-4.
$$

Call it **outer** otherwise. For high words reflect first, replacing
every digit by $d$ minus that digit, and use $b$ in place of $a$.

**Theorem.** Allow the following nine ranks.

| Part | Allowed |
|---|---|
| Low | $a-2\le \lvert x\rvert\le a+1$ |
| Middle | $\lvert x\rvert=r$ |
| High | $b-2\le 7d-\lvert x\rvert\le b+1$ |

There are exactly $3^{21(d-20)}$ largest separated families on these
ranks. They all lift to antichains in three copies. Their common size is

$$
 [z^r](1+z+\cdots+z^d)^7+\binom{a+5}{6}+\binom{b+5}{6}+G(a)+G(b),
$$

where, writing $s=a-12$,

$$
 G(a)=245+890s+656\binom{s}{2}+219\binom{s}{3}
                +35\binom{s}{4}+2\binom{s}{5}.
$$

For $a,b$ as equal as possible this gives an **unrestricted lower bound**
beating the largest single rank by $G(a)+G(b)$ for every $d\ge24$.
Indeed the first three terms count the three ranks of the central
residue modulo $3d+1$. Its maximality among single ranks follows from
[cyclic unimodality](../README.md#2-rank-and-the-lym-inequality).
The upper bound of the theorem uses the displayed rank restriction.

## The construction

Keep the outer words of rank $a-1$ and the inner words of rank $a+1$
with at least five positive digits. On the middle rank delete the
words with three digits equal to $d$ and four positive remaining
digits $w$ of sum $a$ that satisfy the inner inequalities.
Use the reflected rules on the other side.

For the extra choices, fix **two positions and their digits**
$u,v\ge4$ with $u+v=a-3$. List the remaining five digits in any order.

| Set | Digits | Size |
|---|---|---:|
| $X_1$ | $0,0,0,0,2$ | 5 |
| $X_2$ | $0,0,0,1,1$ | 10 |
| $Z$ | $0,0,1,1,1$ | 10 |
| $Y_1$ | $0,0,1,1,2$ | 30 |
| $Y_2$ | $0,1,1,1,1$ | 5 |
| $X_3$ | $1,2,d,d,d$ | 20 |

In each group replace the original $X_1,X_2,X_3$ by any of

$$
 X_1,X_2,X_3\qquad\text{or}\qquad X_1,Z,X_3
              \qquad\text{or}\qquad Y_1,Y_2 .
$$

In particular a raised group removes $X_3$ from the middle.
There are $\binom72(a-10)$ groups on the low side. Order the two
positions by index, then choose the first digit from $4$ through
$a-7$. This counts equal digits correctly too. The high side gives
another $\binom72(b-10)$ groups. They are disjoint.

Put the low words in copy 2, the middle in copy 1 and the high
words in copy 0. Within the low side, being outer persists under
increases. An outer rank-$(a-1)$ word below one of $Z,Y_1,Y_2$
must attain the pair sum $a-3$ in those two distinguished positions.
Indeed the largest target digit is at most $a-7$ and the two
largest are uniquely specified as a pair of positions. Thus such
a predecessor is $X_1$ or $X_2$ in that group, and only $X_2$
can precede $Z$. Likewise $Z$ can precede only one of its own
group's $Y$ words. Each choice is an antichain.

The sum gap from the middle to rank $a-1$ is $3d+1$. With at most
three drops we cannot reach that rank. To reach $Z$ needs $3d$
but it has only two zeros. At rank $a+1$ the gap is $3d-1$ and
there are at most two zeros. Thus the only possible comparison is
$d,d,d\to0,0,1$ with every other digit fixed. Its starting word
was deleted, either by the inner rule or as $X_3$. Apply reflection
on the high side. Finally all low digits are below $a$ and all high
digits above $a$. Seven positions drop, more than the six allowed
over two copies. This proves the antichain claim.

## Reducing the upper bound to two small matching problems

First use [the vacancy argument](../bands.md) with $p=1$, $L=a$,
$U=b$. It removes from each side exactly the words of ranks $a,a+1$
in low notation having at least three zeros, replacing them by at
least as many middle words. To see the description of the removed
words, the sum outside three positions must exceed $a$ or equal
$a$ with the three positions all zero. We return to equality in
this step at the end.

The remaining low words form an ordinary antichain since their ranks
span at most three. The only conflicts with the middle are the moves
$d,d,d\to0,0,1$ described above, with the four fixed digits positive.
Thus represent each potentially conflicting middle word by a
**resource** at rank $a$, namely the same word with the three $d$'s
replaced by zeros. This is a bijection with the rank-$a$ words of
support four (support means the number of positive digits).
A resource compares upwards to its immediate successors of support
five at rank $a+1$ and has **no** predecessors. This convention
reflects exactly the possible conflicts with a middle word.
The two sides use disjoint middle words since the lower resources
come from words with no zeros, and the upper ones from words with
three zeros. Count every other middle word freely. There are no
conflicts directly from low to high, since the sum gap exceeds $3d$.

We now work just on one side, counting resources as vertices.
First eliminate rank $a-2$. Every nonempty set on it has strictly
more immediate successors in rank $a-1$ than its size. Send $1/7$
to each successor. No target receives more than one. If equality
held every neighbour would have all digits positive and every
predecessor of a neighbour would be in the original set. Pick a
word with smallest possible minimum digit, increase another digit
and decrease that minimum. This either exhibits a neighbour with
a zero or contradicts minimality. Replacing by the whole upper
shadow preserves the antichain since a comparison with a retained
higher word would already hold before the replacement. Resources
are unaffected.

We can now bound the inner and outer parts separately, ignoring
comparisons between them. On the inner part only the top rank
$a+1$ will survive at equality. On the outer part a convenient
reference choice is the whole rank $a-1$ together with every
outer resource. It will be possible to change this reference
choice only within the groups of the table.

## Three finite matching rules for arbitrarily large digits

We use three tables of rational edge weights. Here and below a
step changes a digit by one, and a double step changes two distinct
digits by one each. In the reduced problem write **base** for rank
$a-1$ and **top** for rank $a+1$. The intermediate level contains
the ordinary words of rank $a$ and the resources.

| Part | Sources | Targets | Outgoing | Incoming |
|---|---|---|:---:|:---:|
| Inner | Base of support at least four | Ordinary intermediate | $1$ | $\le1$ |
| Inner | Intermediate, plus base of support three | Top | $1$ | $\le1$ |
| Outer | Top and ordinary intermediate | Any lower level | $\ge1$ | $\le1$ |

The first two rules go up, the last goes down. All edges are
comparisons within the indicated part. For the first two rules the
incoming bound is strict when the target has any digit at most five.
For the last rule the outgoing bound is strict except possibly
at $Z,Y_1,Y_2$.

Here is why one finite calculation proves these facts for **all**
$a\ge12$. On level $a+i$ the inner tests say that the five smallest
digits sum to at least $4+i$ and the six smallest to at least $7+i$.
Truncate every digit at five. This preserves the first test since
$4+i\le5$. If it passes, a sixth digit of at least five suffices
for the second test even after truncation. The exceptional outer
sources are also recognisable. Their two largest digits are at least
four, and the other five have one of the displayed patterns at the
relevant level. Their sum forces $u+v=a-3$.

The [tables](matching.json) give a denominator and a list of rows
for each rule. The key consists of the sorted truncated source and
the sorted truncated digits at the positions to be changed, with
the source offset $i$ prepended for the downward rule. Each numerator
applies **per choice of positions**. Missing weights are zero.
The [checker](matching.py) loops over all sorted source patterns,
including any with a five, and otherwise requiring $\sum x_j-i\ge12$.
It checks outgoing sums and all permitted moves. In particular the
double upward moves start at support three and end at support five.
There is no issue with the digit ceiling since $a+1<d$.

To check incoming sums, loop over targets and undo all possible
moves. Truncating a target at **six** retains the information needed
to recover the source at precision five after subtracting one.
For the downward rule precision five suffices, since no digit at
least five is ever decreased. The three checks use respectively
673, 652 and 27 source patterns and 1,438, 1,400 and 61 target
patterns. Only integer addition and comparison are needed.

### Why the inner part must be the top

For either upward rule, any nonempty set $S$ of sources has
**strictly more** neighbours than its size. Take the full set of
allowed neighbours, including zero-weight edges. The weak inequality
follows by summing the outgoing and incoming bounds. Equality would
force every neighbour to receive one unit and every positive
contribution there to come from $S$. In particular all neighbours
would have every digit at least six.

No source in $S$ can have a digit below five since even a used move
would leave that digit at most five. If its smallest digit equals
five, incrementing another position gives an allowed neighbour
still containing a five. So every digit of every word of $S$ is at
least six. Pick a word attaining the minimum over $S$, and increase
a different digit. The resulting neighbour has another predecessor
obtained by decreasing the minimum digit. This predecessor has all
digits at least five, so it sends $1/7$ along each edge by symmetry
of the all-fives pattern. It must belong to $S$, contradicting
minimality.

We can therefore replace any selected sources of the first rule by
all their neighbours for a strict gain. A base word of support three
cannot be below an ordinary intermediate word of support five, and
any conflict with a selected top word would already have existed.
There are no inner base words of support below three. Now apply the
second rule the same way. This proves the unique inner optimum.

### Why only the three choices remain outside

Keep any selected base words and resources. Send the downward
weights from selected top words. If mass $w$ arrives at an ordinary
intermediate word, send $w$ times its table weights on to the base.
If that word is itself selected, it receives nothing and sends its
own table weights. The multiplier is at most one in both cases.
Thus at most one unit arrives at any base word or resource, and
nothing can arrive at a selected one by transitivity. No mass is
lost at the intermediate level.

This bounds the outer part by the number of outer base words plus
the number of outer resources. Any selected top or ordinary
intermediate word with outgoing mass strictly above one makes this
bound strict. Hence the only possible additions to the reference
choice at equality are $Z,Y_1,Y_2$.

In one group take all comparable pairs or triples of the following
forms changing at most three positions in total. Split the stated
weight uniformly over each row.

| Row | Weight |
|---|---:|
| $X_1,Y_1$ | 5 |
| $X_2,Z,Y_1$ | 5 |
| $X_2,Z,Y_2$ | 5 |
| $X_3,Y_1$ | 20 |

Each word receives exactly one by symmetry on the five free
positions. Each row meets a separated family at most once per
pair or triple. Thus a group takes at most 35, and equality forces
every individual pair and triple to be tight. The
[local equality argument](seven.md#why-no-other-choices-fit-inside-a-group)
applies verbatim with $d$ in place of 24. The two fixed digits play
no role in it, even when equal. In brief the $X_1$ indicators all
agree, as do the $X_2$ indicators and the $Z$ indicators. The last
two values add up to the first. This is exactly the three-way choice
above. All other outer base words and resources are forced.

The construction attains the separate upper bounds simultaneously,
including all free middle words. This proves the classification in
the reduced problem.

### Returning to the original family

We must still rule out equality arising from moving words into the
middle. In the [vacancy count](../bands.md#3-counting-when-the-two-sides-overlap)
every shared vacancy receives at most $1/2$ unit. A marked word of
rank $a+1$ has three available replacements per witness and is the
only possible original for that witness and exterior, so an unshared
vacancy of this kind receives at most $1/3$. A rank-$a$ word with
more than three zeros has several witnesses, again giving strict
slack. Equality can therefore move only rank-$a$ words with exactly
three zeros, or their reflections.

Write the four remaining positive digits as $w$. Its replacement
with three $d$'s is a selected resource, necessarily outer.
Decrease a smallest positive digit of the original word by one.
This keeps the two largest values, hence gives an outer base word.
It is forced unless it belongs to $X_1$ or $X_2$. With minimum
one the decrease creates a fourth zero, and with minimum at least
two it leaves at most one digit equal to one. Thus only $X_1$ is
possible, in which case $w$ consists of $1,2,u,v$ and the selected
resource is $X_3$ of that same group. This forces $X_1$ as well.
The base word was already in the original family since only middle
words were inserted. It conflicts with the word we proposed to
move. Reflection gives the same contradiction on the other side.
This completes the proof of the equality statement.

## Two more unrestricted cubes

When $d=26,28$ we can remove **all rank restrictions** and keep
the classification above with $a=b=d/2$.

| $d$ | Best single rank | Maximum | Gain | Number of maximizers |
|---:|---:|---:|---:|---:|
| 24 | 124,878,027 | 124,878,517 | 490 | $3^{84}$ |
| 26 | 198,142,855 | 198,145,125 | 2,270 | $3^{126}$ |
| 28 | 304,189,033 | 304,194,395 | 5,362 | $3^{168}$ |

Here is the extension of the [unrestricted proof for 24](seven.md).
Use the very same full paths, averaging and marking rules with the
new digit bound. Keep one class per orbit of words common to all
our constructions. For each **unordered** pair $4\le u\le v$,
$u+v=a-3$, introduce four more classes for the four rows of the
pair and triple table. Multiply the four budgets by the number
$q$ of groups of this kind on the two sides combined. This is
84 when $u<v$ and 42 when $u=v$. For example at $d=26$ the pairs
are $(4,6)$ and $(5,5)$. The total budget is the size of the common
part plus 35 per group. All words in the six sets for a given pair
receive unit coverage by symmetry and the same budget calculation
as for 24.

The [integer check](seven.cpp) with the weights for
[26](seven26.txt.gz) and [28](seven28.txt.gz) gives the following
strict bounds on the complement of the common part and all six sets.

| $d$ | Restricted graphs | Path classes | Outside orbits | Coverage per outside word |
|---:|---:|---:|---:|---:|
| 26 | 30 | 36,997 | 2,099,303 | $>1+10^{-7}$ |
| 28 | 34 | 54,468 | 3,308,128 | $>1+10^{-7}$ |

See the [commands and rounding bounds](README.md). Every maximum
family is therefore supported on the allowed ranks. The theorem
gives all the equality cases, including the lift of every maximizer.

## Where the rule stops working

The rank restriction eventually matters. For **every** $a\ge21$,
start with the original choice in every group. Write $P_i(x)$ for
the sum of the $i$ largest digits. Use the following tests.

$$
 P_1\le a-12,\qquad P_2\le a-5,\qquad
 P_3\le a-1,\qquad P_4\le a+1.                         \tag{1}
$$

* Add all words of rank $a+3$ passing all four tests.
* Remove the selected words of rank $a+1$ passing the first three.
* Remove middle words with digits $d,d,d-1$ and four remaining
  digits of sum $a+1$ passing the first three tests on those four.

An added word cannot dominate a retained base word since it is
inner. Any rank-$(a+1)$ predecessor was removed. If a middle word
could reach it with at most three drops, choose four positions
without drops. Their middle digits sum to at least $a$ and at most
$a+1$. Each is positive by the bound on $P_3$. For sum $a$ the
other three digits are all $d$ and the middle word is already
absent by the inner rule. For sum $a+1$ they are $d,d,d-1$ and
the new deletion applies. The added low digits remain strictly
below $a$, so the seven drops between sides still hold. The same
modification can be made independently when $b\ge21$ by reflection.

The additional gain on this side, with $t=a-21$, is

$$
 J(a)=4067+6776t+2835\binom t2+574\binom t3
                  +57\binom t4+2\binom t5 .
$$

This is positive from the start. With balanced sides the new stack
beats the nine-rank optimum by **4,067** at $d=41$ and **8,134**
at $d=42$. These are lower bounds for the unrestricted problem.

## Checking both gain formulas

On the original low side start with all of rank $a-1$. Subtract
its inner words, add the selected top words, then charge one for
every inner resource deleted from the middle. There are 35 choices
of its three distinguished positions. For the further improvement
the three distinguished values $d,d,d-1$ have 105 placements. The
four remaining digits are at least two by $P_3\le a-1$ and at
most $a-12$, so these deletions are distinct from the previous ones
and the reflected ones.

The [counting program](count.py) evaluates the following table.
A list of bounds specifies lower bounds on sums of the smallest
one, two, three, etc. digits, equivalent to the upper bounds on
complementary sums. For instance the third smallest digit being
positive is the same as the first three having sum at least one.

| Gain | Multiplier | Length | Sum | Lower bounds |
|---|---:|---:|---:|---|
| $G$ | $+1$ | 7 | $a+1$ | 0, 0, 1, 1, 5, 8 |
| $G$ | $-1$ | 7 | $a-1$ | 0, 0, 0, 0, 3, 6 |
| $G$ | $-35$ | 4 | $a$ | 1, 4, 7 |
| $J$ | $+1$ | 7 | $a+3$ | 0, 0, 2, 4, 8, 15 |
| $J$ | $-1$ | 7 | $a+1$ | 0, 0, 1, 2, 6, 13 |
| $J$ | $-105$ | 4 | $a+1$ | 2, 6, 13 |

The digit ceiling is redundant since all sums are below $d$.
Truncate every digit at seven. All tests are preserved because
successive bounds increase by at most seven. Indeed once the first
truncated digit is reached, its contribution and each later one
suffice for the next increment. Count each sorted pattern with
its multinomial multiplicity. For a given labelled pattern of sum
$s$ with $h>0$ sevens and required total $R\ge s$, there are

$$
 \binom{R-s+h-1}{h-1}
$$

ways to distribute the remaining units among those positions.
If $h=0$, require $R=s$. For $a\ge51$ all totals exceed every
truncated sum, so each count is polynomial of degree at most six.
Checking the seven values $51,\ldots,57$ and every earlier value
in the stated ranges proves the formulas for all $a$.
