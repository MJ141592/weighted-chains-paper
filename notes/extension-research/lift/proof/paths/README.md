# Short chains with weights depending on the words they visit

A separated family can meet a chain in a face with $k$ moving
coordinates at most once. The trick is to give more weight to paths
through words that are hard to cover. Multiplying factors along a
path makes the resulting sums easy to compute even when there are
far too many paths to list.

* [The stack for four letters](column.md) settles $k=12$ in every
  dimension. The bound extends to all separated families on any
  three consecutive residues.
* [Four letters](four.md) gives the optimum and all equality cases for
  67 pairs with $71\le n\le90$ and $12\le k\le16$. See the table for
  the exact range in each dimension.
* [The seven-coordinate rule](family.md) proves the optimum and all
  equality cases on nine ranks for $d\ge24$ and without restrictions
  for $d=26,28$. [Adding another rank](family.md#where-the-rule-stops-working)
  improves this stack for every $d\ge41$.
* [Seven coordinates and 25 letters](seven.md) classifies all $3^{84}$
  optima at $(n,k,d)=(7,3,24)$. Each beats the best single rank by 490.
* [Seven coordinates and 24 letters](odd.md) gives the two orientations
  at $(7,3,23)$. The $2\cdot3^{42}$ optima each beat the best single
  rank by 245.
* [A criterion for the method](criterion.md) explains when products of
  this kind suffice, including the case of several tied constructions.

These results concern arbitrary labelled families. The
[general conjecture](../../README.md) remains open.

## Run the checks

From the repository root, use Python 3.10 or newer and a C++17 compiler
with unsigned 128-bit integers and `__builtin_clzll`, such as Clang or
GCC. Only the standard libraries are needed. Leave assertions enabled.

~~~sh
mkdir -p .context/tmp/path-check
out="$PWD/.context/tmp/path-check"
cd notes/extension-research/lift/proof/paths
python3 -B column.py
python3 -B matching.py
python3 -B count.py
c++ -O3 -std=c++17 seven.cpp -o "$out/seven"
gzip -dc seven.txt.gz | "$out/seven"
for d in 26 28; do
    c++ -O3 -std=c++17 -DDIGITS="$d" seven.cpp -o "$out/seven$d"
    gzip -dc "seven$d.txt.gz" | "$out/seven$d"
done
c++ -O3 -std=c++17 odd.cpp -o "$out/odd"
python3 -B odd.py "$out/odd"
c++ -O3 -std=c++17 four.cpp -o "$out/four"
python3 -B four.py "$out/four"
~~~

For one four-letter pair, append the two numbers, for example
`python3 -B four.py "$out/four" 71 12`. Checking all pairs takes
several minutes. The compressed files contain the weights, with
formats specified in the individual proofs. The programs rebuild
the types, graphs, coverage sums and inequalities from scratch.
No numerical solver or external table of optima is used.

## Why the rounding is rigorous

[dyadic.h](dyadic.h) represents a nonnegative number by integers
$(v,e)$ meaning $v2^e$, with $0\le v\le2^{60}$. In a lower-bound pass,
every right shift rounds down. In an upper-bound pass, it rounds up
whenever a discarded bit was nonzero.

* To add, align to the larger exponent and add the mantissas. When
  the gap exceeds 64, a positive smaller mantissa still rounds to
  zero or one, so a shift of 64 gives the same result. The sum is
  at most $2^{61}$. Shift once if necessary.
* To multiply, use an unsigned 128-bit product, at most $2^{120}$.
  Shift by the excess of its bit length over 60, or zero if smaller.
  Rounding up may yield $2^{60}$, still within the invariant.
* The class normalization in [seven.cpp](seven.cpp) uses a lower
  bound for a ratio. Write the upper denominator as $v2^e$, shifting
  exactly until $2^{50}\le v\le2^{60}$. For budget $w\le10080$ use
  $\lfloor w2^{96}/v\rfloor 2^{-96-e}$. The numerator fits in
  128 bits and the quotient in 60 bits.

All inputs are checked, and only nonnegative additions and products
are propagated. These operations preserve the direction of each
bound. An upward sum is zero exactly when the true sum is zero.
Exponents are signed integers. A path has at most 601 vertices even
at the parameter limit in the four-letter code, with input exponents
bounded in absolute value by 1,000. Even allowing 64 extra bits at
every multiplication and alignment leaves the exponent range well
inside a 32-bit integer. The final comparisons use bounded 128-bit
products or arbitrary-precision Python integers.
