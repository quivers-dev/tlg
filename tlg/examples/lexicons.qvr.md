# One lexicon under several calculi

A claim that a construction requires a particular structural rule is a claim
about a pair of grammars: the same lexical entries derive the construction with
the rule and fail to derive it without. Stating such a pair is only convincing
if the lexicon really is held fixed, since otherwise a difference in the
derivable strings could be due to a difference in the entries.

We make the comparison with the [sequent chart signatures](../chart.qvr.md),
which let several grammars inherit one lexicon. The entries below are used
under the nonassociative calculus $\mathbf{NL}$, the associative calculus
$\mathbf{L}$, and the calculus $\mathbf{LP}$ with exchange. We then add a
structural rule for one mode, test the unit, the additives, and the modalities
within a single enriched grammar, and finally count derivations in an
application grammar.

## Lexical choices

To use the same lexicon in several grammars, we declare the atomic categories in
a signature extending `Sequents`. Each grammar inherits the entries in `Words`
in the same order. Enclosing a lexical category in `Lex` distinguishes an $S$
introduced by the lexicon from an $S$ derived in the chart, so that the latter
cannot serve as a further lexical axiom.

The entries include the name *Kim* of category $N$, the intransitive verb
*runs* of category $N \backslash S$, and a word *lift* of category
$(S/(N \backslash S)) \backslash S$, which seeks a type-lifted subject on its
left. The entries *ab*, *bz*, and *take* have the categories $A/B$, $B/Z$, and
$(A/Z) \backslash S$, and *flip* has $S/N$.

```qvr
import tlg as T
import tlg.chart as H
import std.semiring

object Word : FinSet 16
object Answer : Real 1

deduction signature Vocabulary
    extends H.Sequents
    atoms N, A, B, Z

lexicon Words for Vocabulary
    atoms kim, runs, lifted, ab, bz, take, flip
    "Kim" : Lex(N) = kim
    "runs" : Lex(Bwd(S, N)) = runs
    "lift" : Lex(Bwd(S, Fwd(S, Bwd(S, N)))) = lifted
    "ab" : Lex(Fwd(A, B)) = ab
    "bz" : Lex(Fwd(B, Z)) = bz
    "take" : Lex(Bwd(S, Fwd(A, Z))) = take
    "flip" : Lex(Fwd(S, N)) = flip
```

## Two grammars

The two grammars differ in whether they admit reassociation, with `Tree`
extending $\mathbf{NL}$ and `Sequence` adding association. Since a series of
rotations can return us to a previous tree, several paths through the chart may
lead to the same sequent. We thus use
[Boolean saturation](../chart.qvr.md#saturation) in both grammars and encode
this Boolean result numerically in `tree`.

```qvr
deduction Tree[W = std.semiring.Boolean] : Word -> Word [start=S, depth=16]
    extends Vocabulary, H.NL
    lexicon Words

deduction Sequence[W = std.semiring.Boolean] : Word -> Word [start=S, depth=16]
    extends Vocabulary, H.L
    lexicon Words

program tree : Word -> Answer
    let chart = parse(Tree, sentence)
    let ok = select(chart, 1.0, 0.0)
    return ok
```

## Querying the checked chart

Pass an empty list of additional facts to `goals` to retrieve the complete goals
for an input. The two grammars generate distinct item types, so the constructors
are qualified by their grammar. In each test, `n` fixes the length of the word
tensor.

```qvr
define closed[n : Nat](words : String[Fin n]) : Bool !{} =
    let goals <- Tree.goals(words, Tree.weighted_nil)
    case goals
        Tree.weighted_cons(_, yes, _) =>
            return yes
        Tree.weighted_nil =>
            return false

define flexible[n : Nat](words : String[Fin n]) : Bool !{} =
    let goals <- Sequence.goals(words, Sequence.weighted_nil)
    case goals
        Sequence.weighted_cons(_, yes, _) =>
            return yes
        Sequence.weighted_nil =>
            return false
```

## Hypothetical reasoning

In *Kim runs*, the verb applies directly to the $N$ on its left. To derive *Kim
lift*, we must show that *Kim* has the lifted category that *lift* seeks:

$$
\frac{\dfrac{N \vdash N \qquad S \vdash S}{N \circ N \backslash S \vdash S}\ {\backslash}L}{N \vdash S/(N \backslash S)}\ {/}R
$$

We first combine the $N$ with a hypothetical $N \backslash S$ on its right to
obtain $S$, and discharging the hypothesis yields $S/(N \backslash S)$ from
*Kim* alone. The inference uses a right rule but no structural rule, and so it
is already available in $\mathbf{NL}$. Neither derivation licenses reversing
the order of *Kim* and *runs*.

```qvr
test "a lexicon can require right introduction under NL" [numbers=float64] =
    expect tree(sentence=["Kim", "runs"]) == 1 within 1e-9
    expect closed(n=2, words=["Kim", "lift"])
    expect tree(sentence=["runs", "Kim"]) == 0 within 1e-9
```

## Isolating association

To satisfy the requirement that the last word take an $A/Z$ on its left, we
must be able to derive $A/Z$ from $A/B$ and $B/Z$. Introducing a hypothetical
$Z$ gives us $(A/B \circ B/Z) \circ Z$, which we can reassociate as
$A/B \circ (B/Z \circ Z)$ in $\mathbf{L}$. This makes $B/Z$ and $Z$ sisters
while preserving the order of the two functors. The string *ab bz take* is thus
derivable under `Sequence` and not under `Tree`, and reversing the two functors
fails under both.

```qvr
test "the same lexicon distinguishes L from NL" [numbers=float64] =
    expect not closed(n=3, words=["ab", "bz", "take"])
    expect flexible(n=3, words=["ab", "bz", "take"])
    expect not flexible(n=3, words=["bz", "ab", "take"])
```

## An extension owned by the grammar

A grammar can add structural rules of its own to those of the package. The rule
`borrow_mobile` allows a conclusion at a plain fork to follow from a premise in
the mobile mode. The second lexicon adds entries for both the mobile and fixed
modes, letting us test the effect of a link restricted to one mode
([Hepple, 1995, §5](https://doi.org/10.3115/976973.976992)). It also adds entries that exercise the
unit, an empty argument, the additives, and the unary modalities.

```qvr
deduction signature Extended
    extends Vocabulary, H.L, H.Modes, H.Brackets, H.Additives, H.Unit
    atoms mobile, fixed
    rule borrow_mobile : node(fork(plain, X, Y)) |- rewrite(fork(plain, X, Y), fork(mobile, X, Y))

lexicon Extra for Extended
    atoms mover, locked, unit_word, empty_arg, both_readings, choice, np, projected, protected, wrong, read_pair, makes_pair
    "mobile" : Lex(ModeFwd(mobile, S, N)) = mover
    "fixed" : Lex(ModeFwd(fixed, S, N)) = locked
    "unit" : Lex(Times(S, One)) = unit_word
    "empty" : Lex(Fwd(S, Fwd(A, A))) = empty_arg
    "both" : Lex(Meet(N, A)) = both_readings
    "choice" : Lex(Join(N, A)) = choice
    "also" : Lex(Join(N, N)) = np
    "some" : Lex(Bwd(S, Join(N, A))) = projected
    "ok" : Lex(Diamond(mobile, Boxed(mobile, S))) = protected
    "bad" : Lex(Diamond(mobile, Boxed(fixed, S))) = wrong
    "pair" : Lex(Fwd(S, Times(N, A))) = read_pair
    "a" : Lex(A) = makes_pair

deduction Enriched[W = std.semiring.Boolean] : Word -> Word [start=S, depth=16]
    extends Extended
    lexicon Words, Extra

define admitted[n : Nat](words : String[Fin n]) : Bool !{} =
    let goals <- Enriched.goals(words, Enriched.weighted_nil)
    case goals
        Enriched.weighted_cons(_, yes, _) =>
            return yes
        Enriched.weighted_nil =>
            return false
```

## Checking the mode

Given `borrow_mobile`, the mobile slash should be able to take its argument at a
plain fork, provided the argument occurs on the appropriate side. The fixed
slash should still fail there. For the unary counit
$\Diamond_m \Box_m^{\downarrow} S \vdash S$, we vary whether the two modal
indices agree: the entry *ok* has matching modes and derives $S$, while *bad*
pairs a mobile diamond with a fixed box and does not.

```qvr
test "a downstream mode postulate enables just the chosen residual" =
    expect admitted(n=2, words=["mobile", "Kim"])
    expect not admitted(n=2, words=["fixed", "Kim"])
    expect not admitted(n=2, words=["Kim", "mobile"])
    expect admitted(n=1, words=["ok"])
    expect not admitted(n=1, words=["bad"])
```

## Empty subproofs

The entry for *empty* requires an argument of type $A/A$, which we can derive
from the empty antecedent. The entry for *unit* has type $S \bullet \mathbf{1}$,
so that we must eliminate the unit to obtain $S$. In the two longer strings we
vary only the order of the factors of the product that *pair* selects.

```qvr
test "empty proofs, product and unit are available inside a nonempty input" =
    expect admitted(n=1, words=["empty"])
    expect admitted(n=1, words=["unit"])
    expect admitted(n=3, words=["pair", "Kim", "a"])
    expect not admitted(n=3, words=["pair", "a", "Kim"])
```

## Sharing the context

If *runs* requires an $N$, an expression of category $N \wedge A$ can satisfy
that requirement by projection. An expression of category $N \vee A$ would
require the verb to accept $A$ as well, and so *choice runs* is not derivable.
Substituting $N \vee N$ lets us check that the difficulty lies with the second
disjunct.

When $N \vee A$ is itself the category that a functor requires, as with *some*,
an $N$ suffices to establish the disjunction by introduction.

```qvr
test "a join on the left requires both readings of the lexical item" =
    expect admitted(n=2, words=["both", "runs"])
    expect admitted(n=2, words=["also", "runs"])
    expect not admitted(n=2, words=["choice", "runs"])
    expect admitted(n=2, words=["Kim", "some"])
```

## Adding exchange

The entry for *flip* takes an $N$ to its right by ordinary application. Holding
the two lexical assignments fixed while adding exchange should thus make *Kim
flip* available alongside *flip Kim*, and only in the grammar with exchange.

```qvr
deduction Free[W = std.semiring.Boolean] : Word -> Word [start=S, depth=16]
    extends Vocabulary, H.LP
    lexicon Words

define commuting(words : String[Fin 2]) : Bool !{} =
    let goals <- Free.goals(words, Free.weighted_nil)
    case goals
        Free.weighted_cons(_, yes, _) =>
            return yes
        Free.weighted_nil =>
            return false

test "exchange is opt-in" =
    expect commuting(words=["Kim", "flip"])
    expect not flexible(n=2, words=["Kim", "flip"])
```

## Counting derivations instead

To count derivations in the application fragment, extend the [weighted
signature](../../tlg.qvr.md#application-and-composition) `NonAssociative` and
assign categories without `Lex`. Application combines two nonempty spans into a
strictly longer span, and the only unary rule maps an alias to $N$, so the
grammar is acyclic and the
[counting semiring](https://quivers.dev/reference/stdlib/semiring.qvr/) yields
a finite number. Extending `Lambek` also imports currying and would require a
policy for cyclic dependencies.

*Kim* can receive $N$ from a lexical entry or through `local_name`. This yields
two derivations of *Kim runs*, each of which requires *Kim* to precede *runs*.

```qvr
deduction Counted[W = std.semiring.Counting] : Word -> Word [start=S, depth=5]
    extends T.NonAssociative
    atoms N, alias, named, runs
    rule local_name : span(I, J, alias) |- span(I, J, N)
    lexicon
        "Kim" : N = named
        "Kim" : alias = named
        "runs" : Bwd(S, N) = runs

program count : Word -> Answer
    let chart = parse(Counted, sentence)
    score total = chart.goal_weight()
    return total

test "the same word can contribute through a local lexical rule" [numbers=float64] =
    expect count(sentence=["Kim", "runs"]) == 2 within 1e-9
    expect count(sentence=["runs", "Kim"]) == 0 within 1e-9
```

The comparisons above are made over strings. The
[conformance tests](conformance.qvr.md) make the corresponding comparisons over
individual sequents with the [proof checker](../proof.qvr.md), where a
certificate shows which rule a derivation depends on.

## References

- Hepple, M. (1995). Mixing modes of linguistic description in categorial grammar. In *Seventh Conference of the European Chapter of the Association for Computational Linguistics*. Association for Computational Linguistics. [doi:10.3115/976973.976992](https://doi.org/10.3115/976973.976992)
