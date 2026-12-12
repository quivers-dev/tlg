# Lexical charts for displacement

A separator marks the position where one expression can interrupt another. For a
constituent with at most one separator, the chart below checks whether an
argument can fill that position. A second chart recognizes the permutation
closure for the restricted T fragment. See [Morrill and Valentín (2010,
§§2–5)](https://aclanthology.org/W10-4406/). For proofs at higher sorts and
arbitrary valid separator indices, use the [hypersequent
checker](hypersequent.qvr.md).

## Coordinates and the discontinuous unit

A constituent of category A occupying [I,J) and [K,L) leaves [J,K) available for
an intervening expression. The chart records it as `pair(I,J,K,L,A)`. If both
components are empty, `pair(I,I,K,K,Sep)` represents the discontinuous unit J in
Fig. 1, with endpoints restricted to the boundaries of the input.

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
lexical items sharing the category A. If several split expressions have that
category, a grammar can give each matching pair its own label and remove the
label after the two halves combine. See the [derivation with split lexical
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
last component of the pair, whereas intercalating that string fills the gap
between the components. If the expression we insert itself contains a separator,
that separator remains available in the result.

These rules check the relative positions of the endpoints, presupposing that the
grammar assigns a consistent sort to each category.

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

When the inner endpoints of a pair coincide, the continuous unit I can fill the
gap, yielding X ⊙ I, written `Wrap(X,Unit)`. Which such product counts as a
sentence depends on the grammar. [The block-language
example](examples/wrapping.qvr.md) takes A ⊙ I as its goal.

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

A grammar in the T fragment of §5 assigns each word either an atomic category or
a type of the form (A ↑ I) ↓ B, where A and B are atomic. A word of the latter
type can occur anywhere in a string of type A, yielding a string of type B. We
write this transition as `Insert(B,A)`, with the result first.

By Theorem 7, after choosing a seed we ask whether the remaining occurrences can
be ordered into a sequence of transitions ending in S. To try a transition out
of order, `scan` sets aside the preceding occurrences in a second list.
`consume` removes the chosen transition, and `rewind` restores the preceding
ones before the next choice. Both lists must be empty at the end. The [Mix
example](examples/wrapping.qvr.md#mix) illustrates why the order of occurrences
in the input can vary.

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

Use Boolean saturation for both charts, since the chart can derive the same gap
from a boundary and from a longer interval containing that boundary. The number
of ways of obtaining that gap need not correspond to the number of proofs.
