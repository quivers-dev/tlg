# Lexical charts for displacement

Concatenation is the only mode of combination in the Lambek calculus, so an
expression can combine only with what is adjacent to it. A discontinuous idiom,
a quantifier that takes scope from inside its clause, or a verb cluster whose
arguments are interleaved with its verbs all require an expression to act on
material that it surrounds or that surrounds it. The displacement calculus
([Morrill & Valentín, 2010](https://aclanthology.org/W10-4406/); [Morrill, Valentín, & Fadda,
2011](https://doi.org/10.1007/s10849-010-9129-2)) adds a second mode of combination for this purpose: a string
may contain a *separator* that marks a position where another string can be
inserted, and *wrapping* a string with a separator around a second string
fills that position.

This module gives two charts for fragments of the calculus that a lexicon can
drive directly. The first handles constituents with at most one separator and
checks whether an argument can fill that position. The second recognizes the
permutation closure that arises in a restricted fragment
([Morrill & Valentín, 2010, §§2–5](https://aclanthology.org/W10-4406/)). For proofs at higher sorts and
arbitrary separator indices, use the [hypersequent checker](hypersequent.qvr.md).

## Coordinates and the discontinuous unit

A string with one separator consists of two segments. If a constituent of
category $A$ occupies $[i,j)$ and $[k,l)$ with $j \leq k$, it leaves $[j,k)$
available for an intervening expression, and the chart records it as the item
$\mathsf{pair}(i, j, k, l, A)$ of
[`grammar.yield`](https://github.com/quivers-dev/grammar/blob/main/grammar/yield.qvr.md).
An ordinary $\mathsf{span}(i, j, A)$ has no separator. In the terms of the
calculus these are expressions of sort one and sort zero, respectively.

The discontinuous unit $J$ is the separator by itself: two empty segments
around a gap. The chart derives $\mathsf{pair}(i, i, j, j, \mathit{Sep})$ for
every interval $[i,j)$ between boundaries of the input, including intervals
with a nonempty gap ([Morrill & Valentín, 2010, Fig. 1](https://aclanthology.org/W10-4406/)).

```qvr
import grammar.yield as Y
import categorial as C
import grammar as G

#! Derive Sep at each input interval, including intervals with a nonempty gap
#! between the two empty components of J.
export deduction signature Separators
    extends Y.TwoSpans, C.Categorial
    atoms interval, Sep
    rule token_interval : span(I, J, X) |- interval(I, J)
    rule first_boundary : span(I, J, X) |- interval(I, I)
    rule last_boundary : span(I, J, X) |- interval(J, J)
    rule interval_union : interval(I, K), interval(K, J) |- interval(I, J)
    rule separator : interval(I, J) |- pair(I, I, J, J, Sep)
```

## Lexicalizing a split expression

Assigning `Initial(A)` and `Final(A)` to two words allows the chart to combine
lexical items sharing the category $A$ into one discontinuous constituent:

$$
\frac{[i,j) : \mathit{Initial}(A) \qquad [k,l) : \mathit{Final}(A) \qquad j \leq k}{\mathsf{pair}(i, j, k, l, A)}
$$

If several split expressions have that category, a grammar can give each
matching pair its own label and remove the label after the two halves combine.
See the [derivation with split lexical
entries](examples/wrapping.qvr.md#split-lexical-entries).

```qvr
#! The two halves of a split lexical entry share the label A, which can include
#! an identifier distinguishing homonymous entries.
export deduction signature SplitLexicon
    extends Separators
    atoms Initial, Final
    rule split_entry : span(I, J, Initial(A)), interval(J, K), span(K, L, Final(A)) |- pair(I, J, K, L, A)
```

## Two ways to combine constituents

Concatenating a continuous string with a pair extends either the first or the
last component of the pair. For the rightward division there are two cases,
according to whether the functor or the argument carries the separator,

$$
\frac{\mathsf{pair}(i, j, k, l, A/B) \qquad \mathsf{span}(l, m, B)}{\mathsf{pair}(i, j, k, m, A)}
\qquad
\frac{\mathsf{span}(i, j, A/B) \qquad \mathsf{pair}(j, k, l, m, B)}{\mathsf{pair}(i, k, l, m, A)}
$$

and the leftward division is symmetric. The one separator present in the two
inputs remains in the result.

Intercalation fills the gap. The calculus has two residuals of wrapping: the
extract $A \uparrow B$, a discontinuous functor that wraps around its argument
$B$ to give $A$, written `Extract(A, B)`; and the infix $B \downarrow A$, a
functor that is inserted into a discontinuous argument $B$ to give $A$, written
`Infix(A, B)`. In either case the inserted expression must occupy exactly the
interval between the components:

$$
\frac{\mathsf{pair}(i, j, k, l, A \uparrow B) \qquad \mathsf{span}(j, k, B)}{\mathsf{span}(i, l, A)}
\qquad
\frac{\mathsf{pair}(i, j, k, l, B) \qquad \mathsf{span}(j, k, B \downarrow A)}{\mathsf{span}(i, l, A)}
$$

If the expression we insert itself contains a separator, that separator remains
available in the result, and the two `open` rules yield a `pair` accordingly.

These rules check the relative positions of the endpoints, presupposing that the
grammar assigns a consistent sort to each category. The
[hypersequent checker](hypersequent.qvr.md#sorts-and-residuals) computes sorts
and rejects an ill-sorted formula.

```qvr
#! The one separator present in the two inputs to concatenation remains in the
#! result.
export deduction signature Concatenation
    extends Y.TwoSpans, C.Application
    rule forward_outer : pair(I, J, K, L, Fwd(X, Y)), span(L, M, Y) |- pair(I, J, K, M, X)
    rule forward_inner : span(I, J, Fwd(X, Y)), pair(J, K, L, M, Y) |- pair(I, K, L, M, X)
    rule backward_outer : span(I, J, Y), pair(J, K, L, M, Bwd(X, Y)) |- pair(I, K, L, M, X)
    rule backward_inner : pair(I, J, K, L, Y), span(L, M, Bwd(X, Y)) |- pair(I, J, K, M, X)

#! Extract(X,Y) represents X ↑ Y and Infix(X,Y) represents Y ↓ X. In either case
#! the inserted expression must fill the interval between the components.
export deduction signature Intercalation
    extends Y.TwoSpans
    atoms Extract, Infix
    rule extraction : pair(I, J, K, L, Extract(X, Y)), span(J, K, Y) |- span(I, L, X)
    rule infixation : pair(I, J, K, L, Y), span(J, K, Infix(X, Y)) |- span(I, L, X)
    rule open_extraction : pair(I, J, K, L, Extract(X, Y)), pair(J, M, N, K, Y) |- pair(I, M, N, L, X)
    rule open_infixation : pair(I, J, K, L, Y), pair(J, M, N, K, Infix(X, Y)) |- pair(I, M, N, L, X)
```

## Closing a gap

When the inner endpoints of a pair coincide, the continuous unit $I$ can fill
the gap, yielding $X \odot I$, written `Wrap(X, Unit)`:

$$
\frac{\mathsf{pair}(i, k, k, j, X)}{\mathsf{span}(i, j, X \odot I)}
$$

Which such product counts as a sentence depends on the grammar.
[The block-language example](examples/wrapping.qvr.md#three-equal-blocks) takes
$A \odot I$ as its goal.

```qvr
#! In the discontinuous product X ⊙ I, the continuous unit fills the gap in X.
export deduction signature Close
    extends Y.TwoSpans
    atoms Wrap, Unit
    rule close_unit : pair(I, K, K, J, X) |- span(I, J, Wrap(X, Unit))

export deduction signature OneSeparator
    extends Separators, Concatenation, Intercalation, Close
```

## Permutation closure

A grammar in the T fragment of [Morrill & Valentín (2010, §5)](https://aclanthology.org/W10-4406/)
assigns each word either an atomic category or a type of the form
$(A \uparrow I) \downarrow B$, where $A$ and $B$ are atomic. A word of the
latter type can be inserted anywhere in a string of type $A$, yielding a string
of type $B$. We write this transition as `Insert(B, A)`, with the result first.
The chart for this fragment thus disregards the order of the input and asks
only which words occur and how often.

By their Theorem 7, after choosing a seed we ask whether the remaining
occurrences can be ordered into a sequence of transitions
$A_0 \to A_1 \to \dots \to S$ that starts at the category of the seed. To try a
transition out of order, `scan` sets aside the preceding occurrences in a second
list. `consume` removes the chosen transition, and `rewind` restores the
preceding ones before the next choice. Both lists must be empty at the end. The
[Mix example](examples/wrapping.qvr.md#mix) illustrates why the order of
occurrences in the input can vary.

```qvr
#! Use Seed for atomic categories and Insert for transitions (A ↑ I) ↓ B between
#! atomic categories. The transition may occur anywhere in the string.
export deduction signature PermutationClosure
    extends G.Chart
    atoms Seed, Insert, state, begin, end, step, edge, chain, scan, rewind
    rule seed : span(I, J, Seed(A)) |- edge(I, J, begin, state(A))
    rule transition : span(I, J, Insert(B, A)) |- edge(I, J, state(A), state(B))
    rule last : edge(I, J, X, Y) |- chain(I, J, step(X, Y, end))
    rule prepend : edge(I, K, X, Y), chain(K, J, Z) |- chain(I, J, step(X, Y, Z))
    rule initiate : chain(I, J, Z) |- scan(I, J, begin, end, Z)
    rule defer : scan(I, J, A, L, step(X, Y, R)) |- scan(I, J, A, step(X, Y, L), R)
    rule consume : scan(I, J, X, L, step(X, Y, R)) |- rewind(I, J, Y, L, R)
    rule restore : rewind(I, J, A, step(X, Y, L), R) |- rewind(I, J, A, L, step(X, Y, R))
    rule restart : rewind(I, J, A, end, R) |- scan(I, J, A, end, R)
    rule finish : scan(I, J, state(S), end, end) |- span(I, J, S)
```

## Saturation

Use Boolean saturation for both charts, since the chart can derive the same gap
from a boundary and from a longer interval containing that boundary. The number
of ways of obtaining that gap need not correspond to the number of proofs.

The [labeled calculus](discontinuity.qvr.md) treats the same two discontinuous
implications by natural deduction over string labels, and the
[first-order checker](first_order.qvr.md) represents the positions of a
discontinuous constituent as arguments of a predicate.

## References

- Morrill, G., & Valentín, O. (2010). On calculus of displacement. In *Proceedings of the 10th International Workshop on Tree Adjoining Grammar and Related Frameworks (TAG+10)* (pp. 45-52). Linguistic Department, Yale University. <https://aclanthology.org/W10-4406/>
- Morrill, G., Valentín, O., & Fadda, M. (2011). The displacement calculus. *Journal of Logic, Language and Information*, 20(1), 1-48. [doi:10.1007/s10849-010-9129-2](https://doi.org/10.1007/s10849-010-9129-2)
