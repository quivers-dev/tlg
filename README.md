# Type-logical grammar

`tlg` provides deduction signatures and proof checkers for
[type-logical grammar](tlg.qvr.md) in QVR. A type-logical grammar assigns each
word a formula and takes a string to be grammatical just in case a sequent built
from those formulas is derivable, so that a grammar is the pairing of a lexicon
with a logic ([Lambek, 1958](https://doi.org/10.1080/00029890.1958.11989160); [Moortgat, 1997](https://doi.org/10.1016/B978-044481714-3/50005-9)).
The package keeps the two apart. Lexical assignments are separate from the
logical and structural rules, so we can hold a lexicon fixed while asking which
sequents a change to the calculus licenses.

The residuation laws tie the three connectives of the base logic together,

$$
A \bullet B \vdash C \quad\iff\quad A \vdash C/B \quad\iff\quad B \vdash A \backslash C,
$$

and the calculi differ in the structural rules they add: none for
$\mathbf{NL}$, association for $\mathbf{L}$, exchange for $\mathbf{NLP}$, and
both for $\mathbf{LP}$. Modes, unary modalities, and structural postulates
refine these choices for individual lexical items, and further calculi handle
discontinuous dependencies.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later. Run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.87'
qvr add tlg
```

Quivers resolves `tlg` through its default atproto index. See the
[package guide](https://quivers.dev/reference/qvr/packages/) for version
constraints and lockfiles.

## Choosing a calculus

The modules fall into four groups, according to the question being asked.

| Question | Modules |
|---|---|
| Does a lexicon derive a string under a given logic? | [`tlg`](tlg.qvr.md), [`tlg.chart`](tlg/chart.qvr.md), [`tlg.multimodal`](tlg/multimodal.qvr.md) |
| Is a sequent derivable, and is a given proof correct? | [`tlg.structure`](tlg/structure.qvr.md), [`tlg.postulate`](tlg/postulate.qvr.md), [`tlg.rules`](tlg/rules.qvr.md), [`tlg.proof`](tlg/proof.qvr.md), [`tlg.count`](tlg/count.qvr.md) |
| What does a proof mean? | [`tlg.semantics`](tlg/semantics.qvr.md) |
| How is a discontinuous dependency derived? | [`tlg.discontinuity`](tlg/discontinuity.qvr.md), [`tlg.displacement`](tlg/displacement.qvr.md), [`tlg.hypersequent`](tlg/hypersequent.qvr.md), [`tlg.grishin`](tlg/grishin.qvr.md), [`tlg.first_order`](tlg/first_order.qvr.md) |

Start with [one lexicon under several calculi](tlg/examples/lexicons.qvr.md).
This example extends different signatures from [`tlg.chart`](tlg/chart.qvr.md)
with the same lexical assignments, then varies association and exchange. The
sequent and [Lambek–Grishin](tlg/grishin.qvr.md) charts use Boolean weights,
since reversible structural steps can give several paths to the same sequent.

Use the [application fragments](tlg.qvr.md#application-and-composition) to work
with weighted deduction, or [`tlg.multimodal`](tlg/multimodal.qvr.md) to
distinguish which modes license a structural step. The
[proof checker](tlg/proof.qvr.md) also accepts
[structural postulates](tlg/postulate.qvr.md) over explicitly represented
antecedents, and the [semantic interpretation](tlg/semantics.qvr.md) reads a
lambda term off a checked proof.

To inspect a certificate, call
[`inspect`](tlg/proof.qvr.md#inspecting-a-proof) with its calculus and root
sequent. A valid certificate yields an ordered derivation tree that retains
the sequent and inference at each node. If an inference fails, `inspect` reports
the sequent, reason, and path to the first rejected step. The [worked
inspection](tlg/examples/inspection.qvr.md) also shows how to assign word
positions when a separate analysis identifies the lexical occurrences.

To find out why a sequent fails before searching for a proof, call
[`balance`](tlg/count.qvr.md#the-verdict). In a derivable sequent of a
resource-sensitive calculus, each atom has the same count on both sides, where
the count of $p$ in a formula is the number of its positive occurrences minus
the number of its negative ones:

$$
\sharp_p(A/B) = \sharp_p(B \backslash A) = \sharp_p(A) - \sharp_p(B), \qquad \sharp_p(A \bullet B) = \sharp_p(A) + \sharp_p(B).
$$

An unbalanced sequent is refuted without search, with the atom and the two
counts as the diagnosis. The [worked comparison](tlg/examples/count.qvr.md)
applies the count to relative clauses with and without a gap.

For discontinuous expressions, the package includes a
[labeled calculus](tlg/discontinuity.qvr.md), a
[bounded displacement chart](tlg/displacement.qvr.md), and a
[checker for explicit displacement proofs](tlg/hypersequent.qvr.md). The
[first-order module](tlg/first_order.qvr.md) checks natural deductions in which
predicates can take string endpoints as arguments. Proof search is bounded
where specified by the calculus, and the explicit checkers require the proof as
input.

## Run the examples and tests

From this repository's root, run the following commands. Quivers reads the
`.qvr.md` files directly. The examples include the lexical entries they use.

```sh
qvr lock
qvr fetch
qvr build --offline
qvr test tlg/examples/lexicons.qvr.md
qvr test .
python -m pip install pytest
python -m pytest -q checks
```

## References

The works cited across the modules are collected in
[REFERENCES.md](REFERENCES.md).

- Lambek, J. (1958). The mathematics of sentence structure. *The American Mathematical Monthly*, 65(3), 154-170. [doi:10.1080/00029890.1958.11989160](https://doi.org/10.1080/00029890.1958.11989160)
- Moortgat, M. (1997). Categorial type logics. In *Handbook of logic and language* (pp. 93-177). Elsevier. [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9)

## License

[MIT](LICENSE)
