# Weighted structural control

A relative pronoun might select a clause missing an argument of type
`Dia(Box(B))`. The counit of the adjunction lets this argument occur in a
position requiring `B`. Changing the argument’s position relative to the verb
requires a further structural rule.

```qvr
import categorial as C
```

## A marked gap

The first of the three learnable rules uses the counit to let a functor take a
marked argument on its right. The rules for a missing subject and for a gap
preceding a modifier also require the marked constituent to move rightward past
its sister. The [corresponding sequent
tests](examples/conformance.qvr.md#checking-the-weighted-fragment) isolate these
conditions by varying the structural postulate and the presence of the mark.

To specify which constituents may move in [the sequent chart](chart.qvr.md),
extend `Brackets` and declare a `rewrite` rule for the mode that marks the
constituent.

```qvr
export deduction signature Control
    extends C.Modalities
    rule counit_arg : span(I, J, Fwd(A, B)) |- span(I, J, Fwd(A, Dia(Box(B)))) #[learnable]
    rule perm_arg : span(I, J, Bwd(A, B)) |- span(I, J, Fwd(A, Dia(Box(B)))) #[learnable]
    rule x_comp : span(I, K, Fwd(A, B)), span(K, J, Bwd(C, A)) |- span(I, J, Fwd(C, Dia(Box(B)))) #[learnable]
```
