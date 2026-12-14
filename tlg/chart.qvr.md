# Extending a sequent chart with a lexicon

Changing the structural rules of a grammar can change which strings it accepts
even when every lexical assignment stays fixed. To make that comparison
directly, a grammar should be able to state its lexicon once and choose its
logic by naming it. The difficulty is that the natural presentation of a
[Lambek calculus](https://en.wikipedia.org/wiki/Lambek_calculus), a
[sequent calculus](https://ncatlab.org/nlab/show/sequent+calculus) read from
conclusion to premises, is goal-directed, whereas a
[deduction](https://quivers.dev/guides/deduction/) saturates a set of items
forward from the input.

This module bridges the two by reifying proof obligations as chart items. A
request item asks whether a sequent holds, each rule of the calculus rewrites a
request into the requests for its premises, and an answer item records a sequent
once its premises are answered. We first define the items and the rules that
propagate requests and answers, then state each logical and structural rule of
the calculus as a signature that a grammar may extend, and finally discuss what
saturation computes. The [worked grammars](examples/lexicons.qvr.md) compare
derivations that depend on association and then add a rule that permits
application in one mode only.

## Chart items

A structured antecedent is a binary tree whose leaves are formulas, built by
$\mathsf{hyp}(A)$, $\mathsf{fork}(m, X, Y)$ for a mode $m$, and
$\mathsf{bracket}(m, X)$. The chart uses six kinds of item beyond the lexical
`span(I, J, Lex(A))`:

- $\mathsf{input}(i, j, X)$: the tree $X$ is a bracketing of the words in
  $[i, j)$;
- $\mathsf{need}(X, A)$: the sequent $X \vdash A$ has been requested;
- $\mathsf{done}(X, A)$: the sequent $X \vdash A$ has been proved;
- $\mathsf{via}(X, A, Y, B)$: the sequent $X \vdash A$ follows from the single
  premise $Y \vdash B$;
- $\mathsf{both}(X, A, Y, B, Z, C)$: the sequent $X \vdash A$ follows from the
  two premises $Y \vdash B$ and $Z \vdash C$;
- $\mathsf{rewrite}(X, Y)$: for every goal $A$, the sequent $X \vdash A$ follows
  from $Y \vdash A$.

If three adjacent words each receive a category of the form `Lex(A)`, the chart
records both binary bracketings of the interval, each as an `input` item. Either
tree is thus available as an antecedent even in a calculus that precludes
reassociation within a proof, which is how the chart recognizes a string under
$\mathbf{NL}$ without being told its constituent structure. The number of such
trees over $n$ words is the
[Catalan number](https://en.wikipedia.org/wiki/Catalan_number) $C_{n-1}$.

The rules of `Obligations` propagate requests downward and answers upward:

$$
\frac{\mathsf{via}(X, A, Y, B)}{\mathsf{need}(Y, B)}
\qquad
\frac{\mathsf{via}(X, A, Y, B) \qquad \mathsf{done}(Y, B)}{\mathsf{done}(X, A)}
$$

$$
\frac{\mathsf{both}(X, A, Y, B, Z, C)}{\mathsf{need}(Y, B) \qquad \mathsf{need}(Z, C)}
\qquad
\frac{\mathsf{both}(X, A, Y, B, Z, C) \qquad \mathsf{done}(Y, B) \qquad \mathsf{done}(Z, C)}{\mathsf{done}(X, A)}
$$

`Sequents` adds the identity axiom, $\mathsf{need}(\mathsf{hyp}(A), A)$ yields
$\mathsf{done}(\mathsf{hyp}(A), A)$, and the machinery for left rules. A left
rule acts on a subtree of the antecedent and leaves the goal unchanged, so it is
stated as a `rewrite` of the subtree. The items $\mathsf{node}(X)$ enumerate
the subtrees of a requested antecedent, `inside_left` and `inside_right` lift a
rewrite of a daughter to a rewrite of the fork that contains it, and
`lift_rewrite` turns a rewrite of the whole antecedent into a `via` item.

The left rule for a division needs a premise of its own. An item
$\mathsf{argument}(T, X, B, A)$ records that the subtree $T$ consists of a
functor seeking $B$ and a sister $X$ in the required position. It requests
$X \vdash B$ and, once that sequent is proved, licenses
$\mathsf{rewrite}(T, \mathsf{hyp}(A))$. The same conditions on the position and
category of the argument appear in the [sequent rules for principal formulas in
the antecedent](rules.qvr.md#principal-formulas-in-the-antecedent).

```qvr
import categorial as C

#! The Gentzen and Lambek–Grishin charts share the rules for one and two
#! premises, though only the latter takes a formula as its antecedent.
export deduction signature Obligations
    extends C.Categorial
    atoms Lex, need, done, via, both
    rule ask_premise : via(X, A, Y, B) |- need(Y, B)
    rule use_premise : via(X, A, Y, B), done(Y, B) |- done(X, A)
    rule ask_first_premise : both(X, A, Y, B, Z, C) |- need(Y, B)
    rule ask_second_premise : both(X, A, Y, B, Z, C) |- need(Z, C)
    rule use_premises : both(X, A, Y, B, Z, C), done(Y, B), done(Z, C) |- done(X, A)

#! Given a bracketing T of the words in [I,J), need(T,A) asks whether T entails
#! A. A proof of this sequent licenses done(T,A).
export deduction signature Sequents
    extends Obligations
    atoms input, hyp, fork, plain, bracket, node, rewrite, argument
    rule lexical_hypothesis : span(I, J, Lex(A)) |- input(I, J, hyp(A))
    rule binary_input : input(I, K, X), input(K, J, Y) |- input(I, J, fork(plain, X, Y))
    rule identity : need(hyp(A), A) |- done(hyp(A), A)
    rule inspect : need(X, A) |- node(X)
    rule inspect_left : node(fork(M, X, Y)) |- node(X)
    rule inspect_right : node(fork(M, X, Y)) |- node(Y)
    rule inside_left : node(fork(M, X, Y)), rewrite(X, Z) |- rewrite(fork(M, X, Y), fork(M, Z, Y))
    rule inside_right : node(fork(M, X, Y)), rewrite(Y, Z) |- rewrite(fork(M, X, Y), fork(M, X, Z))
    rule lift_rewrite : need(X, A), rewrite(X, Y) |- via(X, A, Y, A)
    rule ask_argument : argument(T, X, B, A) |- need(X, B)
    rule use_argument : argument(T, X, B, A), done(X, B) |- rewrite(T, hyp(A))
```

## Goal selection

`Sentences` requests the goal $S$ for every bracketing of every interval and
records a proof as an ordinary `span`:

$$
\frac{\mathsf{input}(i, j, X)}{\mathsf{need}(X, S)}
\qquad
\frac{\mathsf{input}(i, j, X) \qquad \mathsf{done}(X, S)}{\mathsf{span}(i, j, S)}
$$

To ask whether a string has some category other than $S$, extend `Sequents` with
a pair of rules that request and record a proof for that category. The rule
recording the proof must preserve both endpoints of the input, since a proper
substring might itself have the category in question.

```qvr
#! The two rules for S can be replaced by extending Sequents with rules for the
#! desired goal.
export deduction signature Sentences
    extends Sequents
    rule ask_sentence : input(I, J, X) |- need(X, S)
    rule finish_sentence : input(I, J, X), done(X, S) |- span(I, J, S)
```

## The two divisions and product

Both division constructors take the result first, so that `Fwd(A, B)` and
`Bwd(A, B)` correspond to $A/B$ and $B \backslash A$, respectively, in the
notation of [Lambek (1958, §8)](https://doi.org/10.1080/00029890.1958.11989160). The rules of the nonassociative
calculus ([Lambek, 1961](https://doi.org/10.1090/psapm/012/9972)) for these connectives are the following,
where $\Delta[\ ]$ is a tree with one distinguished position.

$$
\frac{\Gamma \vdash B \qquad \Delta[A] \vdash C}{\Delta[(A/B,\ \Gamma)] \vdash C}\ {/}L
\qquad
\frac{(\Gamma,\ B) \vdash A}{\Gamma \vdash A/B}\ {/}R
$$

$$
\frac{\Gamma \vdash B \qquad \Delta[A] \vdash C}{\Delta[(\Gamma,\ B \backslash A)] \vdash C}\ {\backslash}L
\qquad
\frac{(B,\ \Gamma) \vdash A}{\Gamma \vdash B \backslash A}\ {\backslash}R
$$

$$
\frac{\Delta[(A,\ B)] \vdash C}{\Delta[A \bullet B] \vdash C}\ {\bullet}L
\qquad
\frac{\Gamma \vdash A \qquad \Delta \vdash B}{(\Gamma,\ \Delta) \vdash A \bullet B}\ {\bullet}R
$$

`Elimination` realizes the two left rules for division as `argument` items, and
`Introduction` realizes the two right rules as `via` items. In proving $A/B$ we
introduce a hypothetical $B$ to the right of the antecedent, while in proving
$B \backslash A$ we introduce it to the left.

For product introduction, the two daughters of the root determine which
hypotheses are available to prove each factor. Product elimination replaces a
single hypothesis by the two factors in their original order, and so it is a
`rewrite` with no premise of its own.

```qvr
#! A left rule for division can use an argument once its sequent has been proved.
export deduction signature Elimination
    extends Sequents
    rule forward_argument : node(fork(plain, hyp(Fwd(A, B)), X)) |- argument(fork(plain, hyp(Fwd(A, B)), X), X, B, A)
    rule backward_argument : node(fork(plain, X, hyp(Bwd(A, B)))) |- argument(fork(plain, X, hyp(Bwd(A, B))), X, B, A)

#! A right rule discharges a hypothesis at the corresponding edge of its
#! immediate premise, irrespective of the internal structure of X.
export deduction signature Introduction
    extends Sequents
    rule discharge_forward : need(X, Fwd(A, B)) |- via(X, Fwd(A, B), fork(plain, X, hyp(B)), A)
    rule discharge_backward : need(X, Bwd(A, B)) |- via(X, Bwd(A, B), fork(plain, hyp(B), X), A)

export deduction signature Product
    extends Sequents
    atoms Times
    rule unpack : node(hyp(Times(A, B))) |- rewrite(hyp(Times(A, B)), fork(plain, hyp(A), hyp(B)))
    rule pair : need(fork(plain, X, Y), Times(A, B)) |- both(fork(plain, X, Y), Times(A, B), X, A, Y, B)
```

## Association and permutation

Following [Hepple (1995, §§2, 5)](https://doi.org/10.3115/976973.976992), we distinguish four calculi
according to whether they permit association and whether they permit exchange:

| | no exchange | exchange |
|---|---|---|
| no association | $\mathbf{NL}$ | $\mathbf{NLP}$ |
| association | $\mathbf{L}$ | $\mathbf{LP}$ |

Each structural rule is a rewrite that applies at any subtree:

$$
\frac{\Delta[((X,\ Y),\ Z)] \vdash C}{\Delta[(X,\ (Y,\ Z))] \vdash C}
\qquad
\frac{\Delta[(X,\ (Y,\ Z))] \vdash C}{\Delta[((X,\ Y),\ Z)] \vdash C}
\qquad
\frac{\Delta[(Y,\ X)] \vdash C}{\Delta[(X,\ Y)] \vdash C}
$$

To see why the two permissions matter independently, consider a leaf embedded in
the left daughter of a tree. Exchange can move the entire daughter to the right,
but moving the leaf alone may first require a change in which constituents are
sisters.

To omit product, extend `Sentences`, `Elimination`, and `Introduction` directly,
along with the signatures for the desired structural rules.

```qvr
export deduction signature Association
    extends Sequents
    rule rotate_left : node(fork(plain, X, fork(plain, Y, Z))) |- rewrite(fork(plain, X, fork(plain, Y, Z)), fork(plain, fork(plain, X, Y), Z))
    rule rotate_right : node(fork(plain, fork(plain, X, Y), Z)) |- rewrite(fork(plain, fork(plain, X, Y), Z), fork(plain, X, fork(plain, Y, Z)))

export deduction signature Permutation
    extends Sequents
    rule exchange : node(fork(plain, X, Y)) |- rewrite(fork(plain, X, Y), fork(plain, Y, X))

export deduction signature NL
    extends Sentences, Elimination, Introduction, Product

export deduction signature L
    extends NL, Association

export deduction signature NLP
    extends NL, Permutation

export deduction signature LP
    extends L, Permutation
```

## Mode-specific operations

In a multimodal calculus ([Moortgat, 1996](https://doi.org/10.1007/BF00159344)), each mode $m$ has
its own product $\bullet_m$ and divisions $\slash_m$ and $\backslash_m$, residuated
with respect to a structural connective of that mode. A functor of category
`ModeFwd(m, A, B)`, that is $A \slash_m B$, can take an argument of category $B$ only
at a fork labeled $m$. The grammar specifies the atom for the mode and the
conditions under which a fork can bear that label. The
[mobile mode](examples/lexicons.qvr.md#an-extension-owned-by-the-grammar)
allows a premise in one mode to establish a conclusion in the plain mode.
Licensing the reverse inference would require a second rule.

The order of the words is given in the input to this chart. Recovering that
order from a hybrid proof term would require a further computation.

```qvr
#! The grammar must construct a fork of the appropriate mode or declare a link
#! that licenses one.
export deduction signature Modes
    extends Sequents, C.Modalities
    atoms ModeTimes
    rule mode_forward : node(fork(M, hyp(ModeFwd(M, A, B)), X)) |- argument(fork(M, hyp(ModeFwd(M, A, B)), X), X, B, A)
    rule mode_backward : node(fork(M, X, hyp(ModeBwd(M, A, B)))) |- argument(fork(M, X, hyp(ModeBwd(M, A, B))), X, B, A)
    rule discharge_mode_forward : need(X, ModeFwd(M, A, B)) |- via(X, ModeFwd(M, A, B), fork(M, X, hyp(B)), A)
    rule discharge_mode_backward : need(X, ModeBwd(M, A, B)) |- via(X, ModeBwd(M, A, B), fork(M, hyp(B), X), A)
    rule unpack_mode : node(hyp(ModeTimes(M, A, B))) |- rewrite(hyp(ModeTimes(M, A, B)), fork(M, hyp(A), hyp(B)))
    rule pair_mode : need(fork(M, X, Y), ModeTimes(M, A, B)) |- both(fork(M, X, Y), ModeTimes(M, A, B), X, A, Y, B)
```

## Unary adjoints

The unary connectives $\Diamond_m$ and $\Box_m^{\downarrow}$ form an
[adjoint pair](https://ncatlab.org/nlab/show/adjunction),
$\Diamond_m A \vdash B$ iff $A \vdash \Box_m^{\downarrow} B$, and $\Diamond_m$
is the logical counterpart of a structural bracket $\langle\ \rangle^m$
([Moortgat, 1996](https://doi.org/10.1007/BF00159344); [Jäger, 2002, Fig. 2](https://aclanthology.org/W02-2221/)):

$$
\frac{\Delta[\langle A \rangle^m] \vdash C}{\Delta[\Diamond_m A] \vdash C}\ {\Diamond}L
\qquad
\frac{\Gamma \vdash A}{\langle \Gamma \rangle^m \vdash \Diamond_m A}\ {\Diamond}R
\qquad
\frac{\Delta[A] \vdash C}{\Delta[\langle \Box_m^{\downarrow} A \rangle^m] \vdash C}\ {\Box^{\downarrow}}L
\qquad
\frac{\langle \Gamma \rangle^m \vdash A}{\Gamma \vdash \Box_m^{\downarrow} A}\ {\Box^{\downarrow}}R
$$

A left rule can change the hypothesis within a bracket while preserving the
bracket itself. The box rule is the case in which the bracket figures in the
inference: it applies only to a boxed hypothesis that the matching bracket
immediately encloses.

```qvr
#! Moving a constituent across a unary bracket requires a postulate for the mode
#! of that bracket.
export deduction signature Brackets
    extends Sequents
    atoms Diamond, Boxed
    rule inspect_inner : node(bracket(M, X)) |- node(X)
    rule inside_bracket : node(bracket(M, X)), rewrite(X, Y) |- rewrite(bracket(M, X), bracket(M, Y))
    rule diamond_left : node(hyp(Diamond(M, A))) |- rewrite(hyp(Diamond(M, A)), bracket(M, hyp(A)))
    rule box_left : node(bracket(M, hyp(Boxed(M, A)))) |- rewrite(bracket(M, hyp(Boxed(M, A))), hyp(A))
    rule diamond_right : need(bracket(M, X), Diamond(M, A)) |- via(bracket(M, X), Diamond(M, A), X, A)
    rule box_right : need(X, Boxed(M, A)) |- via(X, Boxed(M, A), bracket(M, X), A)
```

## Additives

The additive conjunction and disjunction share their context between premises
([Kuznetsov & Okhotin, 2017, §5, Fig. 6](https://doi.org/10.18653/v1/W17-3414)):

$$
\frac{\Gamma \vdash A \qquad \Gamma \vdash B}{\Gamma \vdash A \wedge B}
\qquad
\frac{\Delta[A_i] \vdash C}{\Delta[A_1 \wedge A_2] \vdash C}
\qquad
\frac{\Gamma \vdash A_i}{\Gamma \vdash A_1 \vee A_2}
\qquad
\frac{\Delta[A] \vdash C \qquad \Delta[B] \vdash C}{\Delta[A \vee B] \vdash C}
$$

To introduce $A \wedge B$, both conjuncts must follow from the same antecedent.
If $A \vee B$ occurs in the antecedent, the goal must follow when either
disjunct replaces it within the same context. This is why `branch` preserves
the surrounding structure for both premises, even when a unary bracket encloses
the disjunction.

```qvr
#! A single rewrite would allow us to choose a disjunct. The left rule requires a
#! proof for each disjunct in the entire enclosing context.
export deduction signature Additives
    extends Sequents
    atoms Meet, Join, branch
    rule meet_first : node(hyp(Meet(A, B))) |- rewrite(hyp(Meet(A, B)), hyp(A))
    rule meet_second : node(hyp(Meet(A, B))) |- rewrite(hyp(Meet(A, B)), hyp(B))
    rule meet_right : need(X, Meet(A, B)) |- both(X, Meet(A, B), X, A, X, B)
    rule join_first : need(X, Join(A, B)) |- via(X, Join(A, B), X, A)
    rule join_second : need(X, Join(A, B)) |- via(X, Join(A, B), X, B)
    rule join_left : node(hyp(Join(A, B))) |- branch(hyp(Join(A, B)), hyp(A), hyp(B))
    rule branch_left : node(fork(M, X, Y)), branch(X, U, V) |- branch(fork(M, X, Y), fork(M, U, Y), fork(M, V, Y))
    rule branch_right : node(fork(M, X, Y)), branch(Y, U, V) |- branch(fork(M, X, Y), fork(M, X, U), fork(M, X, V))
    rule use_branch : need(X, A), branch(X, U, V) |- both(X, A, U, A, V, A)
    rule branch_inside : node(bracket(M, X)), branch(X, U, V) |- branch(bracket(M, X), bracket(M, U), bracket(M, V))
```

## Empty arguments and the multiplicative unit

Lambek's calculus requires every antecedent to be nonempty. If the calculus
admits the empty antecedent, we can prove $A/A$ by discharging the sole
hypothesis in $A \vdash A$. This in turn allows us to saturate a functor that
selects $A/A$ without adding a word to the string. The unit $\mathbf{1}$ makes
the empty antecedent available as a formula
([Kuznetsov, 2017, §2](https://doi.org/10.48550/arXiv.1711.06361)):

$$
\frac{\Delta[\ ] \vdash C}{\Delta[\mathbf{1}] \vdash C}\ {\mathbf{1}}L
\qquad
\frac{}{\ \vdash \mathbf{1}}\ {\mathbf{1}}R
$$

Since each lexical entry consumes a token, the chart still requires a nonempty
input. Use [the sequent checker](proof.qvr.md) to ask whether a formula follows
from an empty root.

```qvr
#! An empty antecedent can prove an argument or a factor of a product within a
#! derivation whose lexical entries each consume one token.
export deduction signature EmptyAntecedents
    extends Elimination, Introduction, Product
    atoms empty
    rule empty_left : node(fork(plain, empty, X)) |- rewrite(fork(plain, empty, X), X)
    rule empty_right : node(fork(plain, X, empty)) |- rewrite(fork(plain, X, empty), X)
    rule forward_empty : node(hyp(Fwd(A, B))) |- argument(hyp(Fwd(A, B)), empty, B, A)
    rule backward_empty : node(hyp(Bwd(A, B))) |- argument(hyp(Bwd(A, B)), empty, B, A)
    rule left_identity : need(X, Times(A, B)) |- both(X, Times(A, B), empty, A, X, B)
    rule right_identity : need(X, Times(A, B)) |- both(X, Times(A, B), X, A, empty, B)

export deduction signature Unit
    extends EmptyAntecedents
    atoms One
    rule unit_left : node(hyp(One)) |- rewrite(hyp(One), empty)
    rule unit_right : need(empty, One) |- done(empty, One)
```

## Saturation

With the Boolean semiring of
[`std.semiring`](https://quivers.dev/reference/stdlib/semiring.qvr/), saturation
yields the least set of requests and established sequents closed under the
rules. Since successive rotations can return to a previous sequent, counting
paths would also count the ways of undoing a rotation, and so the weight of a
goal under a counting semiring would not be a number of proofs.

The chart considers all input bracketings. When the structural permissions also
allow arbitrary permutations, it can consider each order of the leaves. To
retrieve complete goals for a larger input, call `Grammar.goals` with an empty
list of additional facts, as in [the worked grammars](examples/lexicons.qvr.md#querying-the-checked-chart).
If the configured term depth or evaluator step budget excludes a derivation,
absence of a result leaves the derivability of the sequent unresolved.

The rules stated here are those of the [explicit sequent
checker](rules.qvr.md), which represents antecedents as values, searches
depth-first, and returns a [certificate](proof.qvr.md#certificates). The
[Lambek–Grishin chart](grishin.qvr.md) reuses `Obligations` for a calculus whose
antecedents are single formulas.

## References

- Hepple, M. (1995). Mixing modes of linguistic description in categorial grammar. In *Seventh Conference of the European Chapter of the Association for Computational Linguistics*. Association for Computational Linguistics. [doi:10.3115/976973.976992](https://doi.org/10.3115/976973.976992)
- Jäger, G. (2002). Residuation, structural rules and context freeness. In *Proceedings of the Sixth International Workshop on Tree Adjoining Grammar and Related Frameworks (TAG+6)* (pp. 151-158). Association for Computational Linguistics. <https://aclanthology.org/W02-2221/>
- Kuznetsov, S. (2017). Eliminating the unit constant in the Lambek calculus with brackets. *arXiv*. [doi:10.48550/arXiv.1711.06361](https://doi.org/10.48550/arXiv.1711.06361)
- Kuznetsov, S., & Okhotin, A. (2017). Conjunctive categorial grammars. In *Proceedings of the 15th Meeting on the Mathematics of Language* (pp. 140-151). Association for Computational Linguistics. [doi:10.18653/v1/W17-3414](https://doi.org/10.18653/v1/W17-3414)
- Lambek, J. (1958). The mathematics of sentence structure. *The American Mathematical Monthly*, 65(3), 154-170. [doi:10.1080/00029890.1958.11989160](https://doi.org/10.1080/00029890.1958.11989160)
- Lambek, J. (1961). On the calculus of syntactic types. In *Structure of language and its mathematical aspects* (Proceedings of Symposia in Applied Mathematics, Vol. 12, pp. 166-178). American Mathematical Society. [doi:10.1090/psapm/012/9972](https://doi.org/10.1090/psapm/012/9972)
- Moortgat, M. (1996). Multimodal linguistic inference. *Journal of Logic, Language and Information*, 5(3-4), 349-385. [doi:10.1007/BF00159344](https://doi.org/10.1007/BF00159344)
