# Type-logical grammar

A [type-logical grammar](https://en.wikipedia.org/wiki/Categorial_grammar)
assigns each word a formula and identifies the grammaticality of a string with
the derivability of a sequent: a string $w_1 \dots w_n$ has category $C$ just in
case $A_1, \dots, A_n \vdash C$ is provable for some choice of lexical formulas
$A_i$ for the $w_i$ ([Lambek, 1958](https://doi.org/10.1080/00029890.1958.11989160);
[Moortgat, 1997](https://doi.org/10.1016/B978-044481714-3/50005-9)). On this view a grammar has two parts that can
be varied independently: (i) the lexicon, which is specific to a language; and
(ii) the logic, which fixes the structural reasoning available to every lexical
item.

The contrast in (1) shows why this independence matters.

- (1a) $a/b,\ b \vdash a$
- (1b) $a/b,\ b/c \vdash a/c$
- (1c) $b,\ a/b \vdash a$

Application (1a) holds in every calculus this package implements. Composition
(1b) requires that the antecedent be rebracketed, and so it holds in the
associative calculus $\mathbf{L}$ but fails in the nonassociative calculus
$\mathbf{NL}$ ([Lambek, 1961](https://doi.org/10.1090/psapm/012/9972)). The reordering in (1c) fails in
both and holds once exchange is added. A lexicon that assigns *Kim* the category
$np$ and *admires* the category $(np \backslash s)/np$ thus licenses different
strings depending on the logic it is paired with, and a question about a
linguistic analysis often takes the form of a question about which pairing
derives the attested strings and no others.

The `tlg` package provides deduction signatures and proof checkers for this
family of logics. This module states the common definitions and develops the
weighted application and composition fragments. The remaining modules are
organized by the kind of object they manipulate: (i)
[`tlg.chart`](tlg/chart.qvr.md) and [`tlg.multimodal`](tlg/multimodal.qvr.md)
give chart signatures that a grammar extends with a lexicon; (ii)
[`tlg.structure`](tlg/structure.qvr.md), [`tlg.postulate`](tlg/postulate.qvr.md),
[`tlg.rules`](tlg/rules.qvr.md), and [`tlg.proof`](tlg/proof.qvr.md) define
structured sequents, the cut-free rules, and search and checking over explicit
proofs; (iii) [`tlg.semantics`](tlg/semantics.qvr.md) reads a lambda term off a
checked proof and [`tlg.count`](tlg/count.qvr.md) screens a sequent by its atom
counts; and (iv) [`tlg.discontinuity`](tlg/discontinuity.qvr.md),
[`tlg.displacement`](tlg/displacement.qvr.md),
[`tlg.hypersequent`](tlg/hypersequent.qvr.md), [`tlg.grishin`](tlg/grishin.qvr.md),
and [`tlg.first_order`](tlg/first_order.qvr.md) cover calculi for discontinuous
dependencies.

## The Lambek calculus

Formulas are built from atoms $p$ by two divisions and a product:

$$
A, B ::= p \mid A/B \mid B \backslash A \mid A \bullet B.
$$

An expression of category $A/B$ yields an $A$ when followed by a $B$, one of
category $B \backslash A$ yields an $A$ when preceded by a $B$, and one of
category $A \bullet B$ is an $A$ followed by a $B$. The constructors of the
shared [category type](https://github.com/quivers-dev/categorial/blob/main/categorial.qvr.md)
take the result first in both divisions, so that `Over(A, B)` is $A/B$ and
`Under(A, B)` is $B \backslash A$. The chart atoms `Fwd(A, B)` and `Bwd(A, B)`
follow the same convention.

The three connectives are related by the *residuation laws*
([Lambek, 1958](https://doi.org/10.1080/00029890.1958.11989160)):

$$
A \bullet B \vdash C \quad\iff\quad A \vdash C/B \quad\iff\quad B \vdash A \backslash C.
$$

That is, the product is a binary operation on types, ordered by derivability,
that has a [right adjoint](https://ncatlab.org/nlab/show/adjunction) in each
argument. An algebra with such an operation is a
[residuated](https://ncatlab.org/nlab/show/residuated+lattice) structure, and the
calculi of this package differ in what else they require of the product:
$\mathbf{NL}$ requires nothing, $\mathbf{L}$ requires associativity,
$\mathbf{NLP}$ requires commutativity, and $\mathbf{LP}$ requires both.

The intended models interpret a type as a set of strings. For languages
$X, Y \subseteq \Sigma^{+}$ over a vocabulary $\Sigma$, let

$$
X \bullet Y = \lbrace xy \mid x \in X,\ y \in Y\rbrace , \qquad
X / Y = \lbrace z \mid \forall y \in Y.\ zy \in X\rbrace , \qquad
Y \backslash X = \lbrace z \mid \forall y \in Y.\ yz \in X\rbrace .
$$

With set inclusion as the order, the subsets of $\Sigma^{+}$ form a
[quantale](https://ncatlab.org/nlab/show/quantale) (without unit), and the three
operations satisfy the residuation laws. $\mathbf{L}$ is sound for this
interpretation and, by a result of [Pentus (1995)](https://doi.org/10.1016/0168-0072(94)00063-9), complete for
it: a sequent is derivable in $\mathbf{L}$ just in case it holds under every
assignment of languages to atoms.

Two further results delimit what the associative calculus can do. First,
[Lambek (1958)](https://doi.org/10.1080/00029890.1958.11989160) shows that the cut rule is admissible in the
sequent presentation, so that derivability is decidable by backward search over
rules whose premises contain only subformulas of the conclusion. Second,
[Pentus (1993)](https://doi.org/10.1109/LICS.1993.287565) shows that the grammars based on $\mathbf{L}$
generate exactly the
[context-free](https://en.wikipedia.org/wiki/Context-free_grammar) languages,
though deciding derivability is NP-complete ([Pentus, 2006](https://doi.org/10.1016/j.tcs.2006.03.018)). The
extensions in this package respond to both limits: structural control by
[modes and modalities](tlg/structure.qvr.md#structural-permissions) refines
which rebracketings and reorderings a lexical item licenses, and the
[displacement](tlg/hypersequent.qvr.md) and
[first-order](tlg/first_order.qvr.md) calculi reach dependencies, such as the
cross-serial pattern of the [Dutch verb
cluster](tlg/examples/first_order.qvr.md#a-dutch-verb-cluster), that are
standardly taken to lie beyond the context-free languages.

## Weighted fragments of type-logical grammar

A chart parser that applies rules forward from the lexicon can attach a weight
from a [semiring](https://quivers.dev/reference/qvr/semirings/) to each item, and
the weight of the goal then sums over derivations. With
[weighted deduction rules](https://quivers.dev/guides/deduction/), application,
composition, and currying each count as one step, which lets us ask how many
ways the same string can be derived. This question differs from whether the
string has a proof at all, since a proof may require a hypothetical argument
that no forward rule introduces. For the latter question, use the
[sequent chart](tlg/chart.qvr.md) or give the [proof checker](tlg/proof.qvr.md)
a sequent and an explicit proof.

```qvr
import categorial as C
export C.Product
export C.product_clause
```

## Application and composition

The application fragment $\mathbf{AB}$ has only the two elimination rules, in
which a functor combines with an adjacent argument:

$$
\frac{[i,k) : A/B \qquad [k,j) : B}{[i,j) : A}
\qquad\qquad
\frac{[i,k) : B \qquad [k,j) : B \backslash A}{[i,j) : A}
$$

Both are derivable in $\mathbf{NL}$, which also permits abstraction over an
argument. The identifier `NonAssociative` retains its meaning from the grammar
bundled with Quivers, where it denotes $\mathbf{AB}$, the fragment of
$\mathbf{NL}$ without division introduction. The
[lifting test](tlg/examples/lexicons.qvr.md#hypothetical-reasoning) compares
the two calculi on a string that needs the introduction rule.

`Associative` adds harmonic composition, the forward instance of which is (1b)
generalized to a secondary functor with $n$ arguments:

$$
\frac{[i,k) : A/B \qquad [k,j) : (\cdots(B/C_n)\cdots)/C_1}{[i,j) : (\cdots(A/C_n)\cdots)/C_1}
$$

Each instance is a theorem of $\mathbf{L}$, though no finite set of such rules
exhausts $\mathbf{L}$, which is closed under hypothetical reasoning of every
order.

```qvr
#! The application fragment of NL omits division introduction.
export deduction signature NonAssociative
    extends C.Application

#! Instantiate the signature at the desired degree of harmonic composition.
export deduction signature Associative
    extends C.HarmonicComposition
```

## Products

When a functor selects a product, `Lambek` allows us to form the product from
adjacent constituents and apply the functor to it, or to curry the functor and
apply it to each factor in turn:

$$
\frac{[i,k) : A \qquad [k,j) : B}{[i,j) : A \bullet B}
\qquad
\frac{[i,j) : C/(A \bullet B)}{[i,j) : (C/B)/A}
\qquad
\frac{[i,j) : (A \bullet B) \backslash C}{[i,j) : B \backslash (A \backslash C)}
$$

The two currying rules are the residuation laws applied twice. A grammar that
counts derivations thus assigns two proofs to a string that can be analyzed
either way. Ambiguity can also arise when a word receives the same category in
two ways, as in the
[counting grammar](tlg/examples/lexicons.qvr.md#counting-derivations-instead).
The [weighted modal rules](tlg/multimodal.qvr.md) provide a separate signature
for deductions that use marked arguments.

```qvr
#! The bundled grammar combines composition with product introduction and
#! currying.
export deduction signature Lambek
    extends Associative, C.Product
```

The [worked grammars](tlg/examples/lexicons.qvr.md) hold one lexicon fixed
across several of these signatures, and the
[conformance tests](tlg/examples/conformance.qvr.md) isolate the contribution of
each rule of the sequent calculus.

## References

- Lambek, J. (1958). The mathematics of sentence structure. *The American Mathematical Monthly*, 65(3), 154-170. [doi:10.1080/00029890.1958.11989160](https://doi.org/10.1080/00029890.1958.11989160)
- Lambek, J. (1961). On the calculus of syntactic types. In *Structure of language and its mathematical aspects* (Proceedings of Symposia in Applied Mathematics, Vol. 12, pp. 166-178). American Mathematical Society. [doi:10.1090/psapm/012/9972](https://doi.org/10.1090/psapm/012/9972)
- Moortgat, M. (1997). Categorial type logics. In *Handbook of logic and language* (pp. 93-177). Elsevier. [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9)
- Pentus, M. (1993). Lambek grammars are context free. In *Proceedings of the Eighth Annual IEEE Symposium on Logic in Computer Science* (pp. 429-433). IEEE. [doi:10.1109/LICS.1993.287565](https://doi.org/10.1109/LICS.1993.287565)
- Pentus, M. (1995). Models for the Lambek calculus. *Annals of Pure and Applied Logic*, 75(1-2), 179-213. [doi:10.1016/0168-0072(94)00063-9](https://doi.org/10.1016/0168-0072(94)00063-9)
- Pentus, M. (2006). Lambek calculus is NP-complete. *Theoretical Computer Science*, 357(1-3), 186-201. [doi:10.1016/j.tcs.2006.03.018](https://doi.org/10.1016/j.tcs.2006.03.018)
