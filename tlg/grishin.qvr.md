# Lambek–Grishin calculus

The Lambek calculus is asymmetric: an antecedent is a structure built by a
product, and a succedent is a single formula. The Lambek–Grishin calculus
$\mathbf{LG}$ ([Moortgat, 2009](https://doi.org/10.1007/s10992-009-9118-6)) restores the symmetry by adding
a coproduct $\oplus$ with its own two residuals, the differences $\oslash$ and
$⦸$, dual to the product $\otimes$ and its divisions. Taken separately, the
two families are mirror images of one another, and what the calculus adds comes
from four *interaction* rules that relate them.

This module states $\mathbf{LG}$ as a chart. Sequents relate one formula to
another, so residuation and monotonicity are rules on pairs of formulas. In the
notation of [the common chart rules](chart.qvr.md#chart-items), `need(A, B)`
asks whether $A \vdash B$ and `done(A, B)` records a proof of it. The
presentation follows the residuation-monotonicity system formalized by
[Kokke (2017, §2)](https://doi.org/10.48550/arXiv.1709.00728). We state the residuated family, then the
coresiduated family, then the interaction rules, and finally the rules that
connect the chart to a lexicon.

## Residuation

The product and its divisions satisfy the residuation laws,

$$
A \otimes B \vdash C \quad\iff\quad B \vdash A \backslash C \quad\iff\quad A \vdash C / B,
$$

where `Times(A, B)` is $A \otimes B$, `Bwd(C, A)` is $A \backslash C$, and
`Fwd(C, B)` is $C / B$. Each direction of each equivalence is a one-premise
rule. In addition, every connective is monotone in each argument up to
polarity: the product preserves the order in both arguments, and a division
preserves it in the result and reverses it in the argument.

$$
\frac{A \vdash B \qquad C \vdash D}{A \otimes C \vdash B \otimes D}
\qquad
\frac{A \vdash B \qquad C \vdash D}{A / D \vdash B / C}
\qquad
\frac{A \vdash B \qquad C \vdash D}{B \backslash C \vdash A \backslash D}
$$

The axiom $A \vdash A$ is stated for an arbitrary formula. For a compound
formula it is derivable from atomic identities by monotonicity, the derived
identity that [Kokke (2017, §2)](https://doi.org/10.48550/arXiv.1709.00728) calls ax′.

```qvr
import tlg.chart as H

export deduction signature Residuation
    extends H.Obligations
    atoms Times
    rule axiom : need(A, A) |- done(A, A)
    rule to_left : need(Times(A, B), C) |- via(Times(A, B), C, B, Bwd(C, A))
    rule to_right : need(Times(A, B), C) |- via(Times(A, B), C, A, Fwd(C, B))
    rule from_left : need(B, Bwd(C, A)) |- via(B, Bwd(C, A), Times(A, B), C)
    rule from_right : need(A, Fwd(C, B)) |- via(A, Fwd(C, B), Times(A, B), C)
    rule product_order : need(Times(A, C), Times(B, D)) |- both(Times(A, C), Times(B, D), A, B, C, D)
    rule forward_order : need(Fwd(A, D), Fwd(B, C)) |- both(Fwd(A, D), Fwd(B, C), A, B, C, D)
    rule backward_order : need(Bwd(C, B), Bwd(D, A)) |- both(Bwd(C, B), Bwd(D, A), A, B, C, D)
```

## Coresiduation

The coproduct and its differences satisfy the dual laws,

$$
C \vdash B \oplus A \quad\iff\quad B\thinspace ⦸\thinspace C \vdash A \quad\iff\quad C \oslash A \vdash B,
$$

where `Plus(B, A)` is $B \oplus A$, `MinusLeft(C, B)` is $B\thinspace ⦸\thinspace C$, and
`MinusRight(C, A)` is $C \oslash A$. In both difference constructors the
minuend $C$ thus occurs first. The coproduct preserves the order in both
arguments, and a difference preserves it in the minuend and reverses it in the
subtrahend:

$$
\frac{A \vdash B \qquad C \vdash D}{A \oplus C \vdash B \oplus D}
\qquad
\frac{A \vdash B \qquad C \vdash D}{D\thinspace ⦸\thinspace A \vdash C\thinspace ⦸\thinspace B}
\qquad
\frac{A \vdash B \qquad C \vdash D}{A \oslash D \vdash B \oslash C}
$$

The coproduct here is multiplicative, whereas `Join` in
[the sequent chart](chart.qvr.md#additives) represents additive disjunction.

```qvr
export deduction signature Coresiduation
    extends Residuation
    atoms Plus, MinusLeft, MinusRight
    rule co_left : need(C, Plus(B, A)) |- via(C, Plus(B, A), MinusLeft(C, B), A)
    rule co_right : need(C, Plus(B, A)) |- via(C, Plus(B, A), MinusRight(C, A), B)
    rule co_from_left : need(MinusLeft(C, B), A) |- via(MinusLeft(C, B), A, C, Plus(B, A))
    rule co_from_right : need(MinusRight(C, A), B) |- via(MinusRight(C, A), B, C, Plus(B, A))
    rule sum_order : need(Plus(A, C), Plus(B, D)) |- both(Plus(A, C), Plus(B, D), A, B, C, D)
    rule left_difference_order : need(MinusLeft(A, D), MinusLeft(B, C)) |- both(MinusLeft(A, D), MinusLeft(B, C), A, B, C, D)
    rule right_difference_order : need(MinusRight(A, D), MinusRight(B, C)) |- both(MinusRight(A, D), MinusRight(B, C), A, B, C, D)
```

## Interaction

The four interaction rules share the premise
$A \otimes B \vdash C \oplus D$. Each moves one factor of the product and one
summand of the coproduct across the turnstile, leaving a difference on the left
and a division on the right:

$$
\frac{A \otimes B \vdash C \oplus D}{C\thinspace ⦸\thinspace A \vdash D / B}
\qquad
\frac{A \otimes B \vdash C \oplus D}{C\thinspace ⦸\thinspace B \vdash A \backslash D}
\qquad
\frac{A \otimes B \vdash C \oplus D}{B \oslash D \vdash A \backslash C}
\qquad
\frac{A \otimes B \vdash C \oplus D}{A \oslash D \vdash C / B}
$$

Their conclusions differ in which factor of the product occurs in the difference
and which summand of the coproduct occurs in the division. These are the
distributivity laws by which [Moortgat (2009)](https://doi.org/10.1007/s10992-009-9118-6) links the two
families. Unlike association or exchange, they leave the product itself nonassociative and
noncommutative: adding them does not make $P \otimes Q \vdash Q \otimes P$
derivable, as the [direction test](examples/grishin.qvr.md#direction-and-order)
confirms. Since `via` records the step from the
conclusion to the premise needed to prove it, the shared premise occurs last in
each clause. The [four derivation
tests](examples/grishin.qvr.md#four-contrasts) compare the grammars with and
without interaction.

```qvr
export deduction signature Interaction
    extends Coresiduation
    rule left_forward : need(MinusLeft(A, C), Fwd(D, B)) |- via(MinusLeft(A, C), Fwd(D, B), Times(A, B), Plus(C, D))
    rule left_backward : need(MinusLeft(B, C), Bwd(D, A)) |- via(MinusLeft(B, C), Bwd(D, A), Times(A, B), Plus(C, D))
    rule right_backward : need(MinusRight(B, D), Bwd(C, A)) |- via(MinusRight(B, D), Bwd(C, A), Times(A, B), Plus(C, D))
    rule right_forward : need(MinusRight(A, D), Fwd(C, B)) |- via(MinusRight(A, D), Fwd(C, B), Times(A, B), Plus(C, D))
```

## Lexical hypotheses

For each binary bracketing of the words in a sentence, the chart asks whether
the product of the categories assigned by the lexicon entails $S$. To use both
families of connectives with interaction, extend `LG` and assign each word a
category of the form `Lex(A)`. Extending `Sentences` alone restricts the grammar
to the residuated family, while extending `Sentences` and `Coresiduation` makes
both families available independently.

Set a term depth that accommodates the intermediate formulas in a proof and use
Boolean saturation. Residuation can return the chart to a previous request, so
the number of paths depends on how often the chart revisits it. The same
restriction applies to reversible steps in
[the sequent chart](chart.qvr.md#saturation).

```qvr
export deduction signature Sentences
    extends Residuation
    atoms phrase
    rule word : span(I, J, Lex(A)) |- phrase(I, J, A)
    rule product : phrase(I, K, A), phrase(K, J, B) |- phrase(I, J, Times(A, B))
    rule request : phrase(I, J, A) |- need(A, S)
    rule complete : phrase(I, J, A), done(A, S) |- span(I, J, S)

export deduction signature LG
    extends Sentences, Interaction
```

[The worked grammar](examples/grishin.qvr.md) illustrates why deriving a
transitive sentence with two quantified arguments need not test any of the four
interaction schemata. The chart establishes derivability, leaving open how many
scope readings the continuation translation of
[Kokke (2017, §§4–5)](https://doi.org/10.48550/arXiv.1709.00728) would yield.

## References

- Kokke, W. (2017). Formalising type-logical grammars in Agda. *arXiv*. [doi:10.48550/arXiv.1709.00728](https://doi.org/10.48550/arXiv.1709.00728)
- Moortgat, M. (2009). Symmetric categorial grammar. *Journal of Philosophical Logic*, 38(6), 681-710. [doi:10.1007/s10992-009-9118-6](https://doi.org/10.1007/s10992-009-9118-6)
