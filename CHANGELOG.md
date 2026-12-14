# Changelog

## 0.3.0

- Add `tlg.count` with the polarity occurrences, count, and order of a category.
- Report with `balance` whether each atom has the same count on both sides of a sequent, naming the atom and the two counts when it does not.
- Refute an unbalanced sequent without search through `count.search` and `count.prove`, and report when weakening, contraction, expansion, or an additive formula makes the count inapplicable.
- State the inference rules, residuation laws, and translations of every module in mathematical notation.
- Link each citation to its DOI and collect the references in `REFERENCES.md`.

## 0.2.0

- Inspect an explicit proof to recover a shared derivation tree labelled with sequents and inferences.
- Report the first rejected inference with its sequent and child path. Leave lexical locations to the analysis that aligns the proof.
- Add package overviews and link the literate modules to related operations and examples.
