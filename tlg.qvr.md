# Type-logical grammar

The `tlg` package provides weighted deduction signatures and proof checkers
for type-logical grammar. This module develops the weighted application and
composition fragments. To reason with hypothetical arguments, use the
[sequent chart](tlg/chart.qvr.md) or give the [proof checker](tlg/proof.qvr.md)
a sequent and an explicit proof. The [worked grammars](tlg/examples/lexicons.qvr.md)
compare calculi that share a lexicon but license different derivations.

Other modules change the structural operations or the formulas that the grammar
uses. [Multimodal deduction](tlg/multimodal.qvr.md) distinguishes which modes
license a structural step. The [Lambek–Grishin chart](tlg/grishin.qvr.md),
[displacement checker](tlg/hypersequent.qvr.md), and [first-order
checker](tlg/first_order.qvr.md) cover related calculi. The
[discontinuity module](tlg/discontinuity.qvr.md) represents separate components
with labels.

## Weighted fragments of type-logical grammar

With weighted deduction rules, application, composition, and currying each count
as one step. This lets us ask how often the same string can be derived. A
separate question is whether a sentence has a proof, even if that proof requires
a hypothetical argument. For that question, use [native sequent
chart](tlg/chart.qvr.md).

```qvr
import categorial as C
export C.Product
export C.product_clause
```

## Application and composition

The two calculi compared in [lifting test](tlg/examples/lexicons.qvr.md) both
preclude association. The application fragment (AB) permits a functor to combine
with its argument, while nonassociative Lambek calculus (NL) also permits
abstraction over that argument. The identifier `NonAssociative` retains its
meaning from the bundled grammar, where it denotes AB.

```qvr
#! The application fragment of NL omits division introduction.
export deduction signature NonAssociative
    extends C.Application

#! Instantiate the signature at the desired degree of harmonic composition.
export deduction signature Associative
    extends C.HarmonicComposition
```

## Products

When a functor selects a product, `Lambek` allows us to form the product and
apply the functor to it, or to curry the functor and apply it to each factor in
turn. A grammar that counts these derivations separately assigns two proofs to
the same string. Ambiguity can also arise when a word receives the same category
in two ways, as in [the local counting grammar](tlg/examples/lexicons.qvr.md).
The [weighted modal rules](tlg/multimodal.qvr.md) provide a separate signature
for deductions that use marked arguments.

```qvr
#! The bundled grammar combines composition with product introduction and
#! currying.
export deduction signature Lambek
    extends Associative, C.Product
```
