# Weighted structural control

A relative pronoun selects a clause that is missing an argument, and the
position of the missing argument is not always at the edge of the clause where
an ordinary division could discharge it. The multimodal answer
([Moortgat, 1996](https://doi.org/10.1007/BF00159344)) is to mark the missing argument with a pair
of unary modalities and to license a structural rule only for marked
constituents. The pronoun then selects a clause missing an argument of type
$\Diamond\Box^{\downarrow} B$. The marked hypothesis may move to a peripheral
position, and the law

$$
\Diamond\Box^{\downarrow} B \vdash B
$$

lets it occur where the verb requires a plain $B$. This law is the counit of
the [adjunction](https://ncatlab.org/nlab/show/adjunction) between $\Diamond$
and $\Box^{\downarrow}$.

The [sequent chart](chart.qvr.md#unary-adjoints) and the
[proof checker](proof.qvr.md) treat these steps as hypothetical reasoning, which
makes each derivation hard to count. This module instead compiles three
derivable patterns of structural control into forward rules over spans, each
with a learnable weight, for grammars that need to score or count derivations
in the [weighted fragment](../tlg.qvr.md#weighted-fragments-of-type-logical-grammar).

```qvr
import categorial as C
```

## A marked gap

Each rule rewrites the category of a single span into one that seeks a marked
argument $\Diamond\Box^{\downarrow} B$ on its right, written
`Fwd(A, Dia(Box(B)))`. Every conclusion is derivable in the sequent calculus
from its premises under the structural assumption stated with it.

$$
\frac{[i,j) : A/B}{[i,j) : A/\Diamond\Box^{\downarrow} B}\ \text{counit}
\qquad
\frac{[i,j) : B \backslash A}{[i,j) : A/\Diamond\Box^{\downarrow} B}\ \text{perm}
\qquad
\frac{[i,k) : A/B \qquad [k,j) : A \backslash C}{[i,j) : C/\Diamond\Box^{\downarrow} B}\ \text{x-comp}
$$

The first rule uses only the counit: a functor that takes $B$ on its right can
take a marked $B$ there, since the marked argument entails the plain one. The
second requires in addition that a marked constituent may move rightward past
its sister, so that a functor seeking its argument on the left finds it on the
right. The third composes a rightward functor with a leftward functor over its
result, which requires both association and the same movement of the marked
constituent across the second functor. The [corresponding sequent
tests](examples/conformance.qvr.md#checking-the-weighted-fragment) isolate these
conditions by varying the structural postulate and the presence of the mark.

A potential worry is that compiling the three patterns into rules loses the
generality of the postulates they follow from. While the rules do cover only
these three configurations, each use of structural control then counts as one
weighted step, which is what a grammar that scores derivations requires. A
grammar that needs the postulates in full generality gives up that property. To
specify which
constituents may move in the sequent chart instead, extend
[`Brackets`](chart.qvr.md#unary-adjoints) and declare a `rewrite` rule for the
mode that marks the constituent, or state the movement as a
[postulate](structure.qvr.md#presets) for the proof checker.

```qvr
export deduction signature Control
    extends C.Modalities
    rule counit_arg : span(I, J, Fwd(A, B)) |- span(I, J, Fwd(A, Dia(Box(B)))) #[learnable]
    rule perm_arg : span(I, J, Bwd(A, B)) |- span(I, J, Fwd(A, Dia(Box(B)))) #[learnable]
    rule x_comp : span(I, K, Fwd(A, B)), span(K, J, Bwd(C, A)) |- span(I, J, Fwd(C, Dia(Box(B)))) #[learnable]
```

## References

- Moortgat, M. (1996). Multimodal linguistic inference. *Journal of Logic, Language and Information*, 5(3-4), 349-385. [doi:10.1007/BF00159344](https://doi.org/10.1007/BF00159344)
