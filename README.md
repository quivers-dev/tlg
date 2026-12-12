# Type-logical grammar

`tlg` provides deduction signatures and proof checkers for type-logical
grammar in QVR. It separates lexical assignments from the logical and
structural rules, so we can hold a lexicon fixed while asking which sequents a
change to the calculus licenses.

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

Start with [one lexicon under several calculi](tlg/examples/lexicons.qvr.md).
This example extends different signatures from [`tlg.chart`](tlg/chart.qvr.md)
with the same lexical assignments, then varies association and exchange. The
sequent and [Lambek–Grishin](tlg/grishin.qvr.md) charts use Boolean weights,
since reversible structural steps can give several paths to the same sequent.

Use the [application fragments](tlg.qvr.md) to work with weighted deduction,
or [`tlg.multimodal`](tlg/multimodal.qvr.md) to distinguish which modes license
a structural step. The [proof checker](tlg/proof.qvr.md) also accepts
[structural postulates](tlg/postulate.qvr.md) over explicitly represented
antecedents.

To inspect a certificate, call `tlg.proof.inspect` with its calculus and root
sequent. A valid certificate yields an ordered derivation tree that retains
the sequent and inference at each node. If an inference fails, inspect reports
the sequent, reason, and path to the first rejected step. The [worked
inspection](tlg/examples/inspection.qvr.md) also shows how to assign word
positions when a separate analysis identifies the lexical occurrences.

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

## License

[MIT](LICENSE)
