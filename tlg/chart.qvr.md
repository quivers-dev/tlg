# Extending a sequent chart with a lexicon

Changing a grammar’s structural rules can affect which strings it accepts even
when the lexical assignments are fixed. In [The worked
grammars](examples/lexicons.qvr.md), we first compare the derivations that
depend on association and then add a rule that permits application in a
particular mode.

## Chart items

If three adjacent words each receive a category of the form `Lex(A)`, the chart
records both possible bracketings over the interval [I,J). An item
`input(I,J,T)` records one such tree. Either tree is available as an antecedent
even in a calculus that precludes reassociation within a proof.

An item `via(X,A,Y,B)` records that X entails A if Y entails B. When a step
requires two premises, `both` records the sequents that must be established.

For a division in the antecedent, `argument` records the constituent pair and
the sequent for the argument. Once the argument proof succeeds, the pair can be
replaced by the application’s result within the antecedent. The same conditions
on the position and category of the argument appear in the [sequent rules for
principal formulas in the
antecedent](rules.qvr.md#principal-formulas-in-the-antecedent).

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

To ask whether a string has some category other than `S`, extend `Sequents` with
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

Both division constructors take the result first, so that `Fwd(A,B)` and
`Bwd(A,B)` correspond to A/B and B\A, respectively, in [Lambek’s
notation](https://www.cs.cmu.edu/~fp/courses/15836-f23/misc/Lambek58.pdf) (§8).
In proving the former we introduce a hypothetical B to the right of the
antecedent, while in proving the latter we introduce it to the left.

For product introduction the two daughters of the root determine which hypotheses
are available to prove each factor. Product elimination replaces a single
hypothesis by the two factors in their original order.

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

Following [Hepple (1995, §§2, 5)](https://aclanthology.org/E95-1018/), we
distinguish four calculi (NL, L, NLP, and LP) according to whether they permit
association and whether they permit exchange. To see why these permissions matter
independently, consider a leaf embedded in the left daughter of a tree. Exchange
can move the entire daughter to the right, but moving the leaf alone may first
require a change in which constituents are sisters.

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

A functor of category `ModeFwd(m,A,B)` can take an argument of category B only
at a fork labeled `m`. The grammar specifies the atom for the mode and the
conditions under which a fork can bear that label. The [mobile
mode](examples/lexicons.qvr.md) allows a premise in one mode to establish a
conclusion in the plain mode. Licensing the reverse inference would require a
second rule.

The order of the words is given in the input to this chart. Recovering that order
from a hybrid proof term would require a further computation.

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

The adjunction between diamond and box gives the introduction and elimination
rules for a structural bracket. A left rule can change the hypothesis within the
bracket while preserving the bracket itself. The box rule is a case in which the
bracket figures in the inference. See [Jäger 2002, Fig.
2](https://aclanthology.org/W02-2221/).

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

To introduce A ∧ B, both conjuncts must follow from the same antecedent. If A ∨
B occurs in the antecedent, the goal must follow when either disjunct replaces
it within the same context. This is why `branch` preserves the surrounding
structure for both premises, even when a unary bracket encloses the disjunction.
See [Kuznetsov and Okhotin 2017, §5, Fig.
6](https://aclanthology.org/W17-3414/).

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

If the calculus admits the empty antecedent, we can prove A/A by discharging the
sole hypothesis in A ⇒ A. This in turn allows us to saturate a functor that
selects A/A without adding a word to the string. The unit makes the empty
antecedent available as a formula ([Kuznetsov (2017,
§2)](https://arxiv.org/abs/1711.06361)).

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

With `std.semiring.Boolean`, saturation yields the least set of requests and
established sequents closed under the rules. Since successive rotations can
return to a previous sequent, counting paths would also count the ways of
undoing a rotation.

The chart considers all input bracketings. When the structural permissions also
allow arbitrary permutations, it can consider each order of the leaves. To
retrieve complete goals for a larger input, call `Grammar.goals` with an empty
list of additional facts, as in [the worked grammars](examples/lexicons.qvr.md).
If the configured term depth or evaluator step budget excludes a derivation,
absence of a result leaves the sequent’s derivability unresolved.
