# Testing Lambek–Grishin interaction

The residuated connectives suffice to derive *someone loves everyone* with the
lexical assignments below. To test the [Lambek–Grishin interaction
rules](../grishin.qvr.md#interaction), we use sequents containing a coproduct as
well as a product.

## Two quantified arguments

The lexical assignments give both *someone* and *everyone* the product of a
determiner and a noun. The category of *loves* predicts an object on its right
and a subject on its left, so that *someone loves everyone* is derivable. The
relative scope of its quantifiers depends on how the derivation is interpreted.
See [Kokke (2017, §5)](https://arxiv.org/abs/1709.00728).

```qvr
import tlg.grishin as G
import std.semiring

object Word : FinSet 16

deduction Scope[W = std.semiring.Boolean] : Word -> Word [start=S, depth=18]
    extends G.LG
    atoms N, NP, someone, loves, everyone
    lexicon
        "someone" : Lex(Times(Fwd(NP, N), N)) = someone
        "loves" : Lex(Fwd(Bwd(S, NP), NP)) = loves
        "everyone" : Lex(Times(Fwd(NP, N), N)) = everyone

define sentence(words : String[Fin 3]) : Bool !{} =
    let goals <- Scope.goals(words, Scope.weighted_nil)
    case goals
        Scope.weighted_cons(_, yes, _) =>
            return yes
        Scope.weighted_nil =>
            return false

test "two quantified arguments combine with the transitive verb" =
    expect sentence(words=["someone", "loves", "everyone"])
    expect not sentence(words=["someone", "everyone", "loves"])
```

## Asking about two formulas

To test an entailment directly, the extension to `G.Coresiduation` assigns the
first input token the antecedent and the second the succedent. The span can
complete only if this antecedent entails that succedent.

```qvr
deduction signature Query
    extends G.Coresiduation
    atoms P, Q, R, Given, Target, query
    rule combine : span(I, K, Given(A)), span(K, J, Target(B)) |- query(I, J, A, B)
    rule seek : query(I, J, A, B) |- need(A, B)
    rule accept : query(I, J, A, B), done(A, B) |- span(I, J, S)
```

## A common premise

Let A be P, B be Q, C be `MinusRight(Times(P,Q),R)`, and D be R. By
coresiduation, proving `Times(A,B) ⇒ Plus(C,D)` reduces to proving `C ⇒ C`.
Pairing `left1`, `left2`, `right1`, and `right2` with `a`, `b`, `c`, and `d`,
respectively, gives us the conclusions of the four interaction rules applied to
this common premise.

```qvr
lexicon Sequents for Query
    atoms label
    "pq" : Given(Times(P, Q)) = label
    "dual" : Target(Plus(MinusRight(Times(P, Q), R), R)) = label
    "left1" : Given(MinusLeft(P, MinusRight(Times(P, Q), R))) = label
    "left2" : Given(MinusLeft(Q, MinusRight(Times(P, Q), R))) = label
    "right1" : Given(MinusRight(Q, R)) = label
    "right2" : Given(MinusRight(P, R)) = label
    "a" : Target(Fwd(R, Q)) = label
    "b" : Target(Bwd(R, P)) = label
    "c" : Target(Bwd(MinusRight(Times(P, Q), R), P)) = label
    "d" : Target(Fwd(MinusRight(Times(P, Q), R), Q)) = label
    "flipped" : Target(Plus(R, MinusRight(Times(P, Q), R))) = label
    "other" : Given(P) = label
    "left" : Target(Plus(Q, MinusLeft(P, Q))) = label
    "swap" : Target(Times(Q, P)) = label
```

## Holding the lexicon fixed

Both grammars use the same lexical assignments. `Full` adds all four interaction
rules to the coresiduated grammar. Each deduction generates its own goal type,
so a different function extracts each answer.

```qvr
deduction Independent[W = std.semiring.Boolean] : Word -> Word [start=S, depth=18]
    extends Query
    lexicon Sequents

deduction Full[W = std.semiring.Boolean] : Word -> Word [start=S, depth=18]
    extends Query, G.Interaction
    lexicon Sequents

define independent(x : String, y : String) : Bool !{} =
    let goals <- Independent.goals([x, y], Independent.weighted_nil)
    case goals
        Independent.weighted_cons(_, yes, _) =>
            return yes
        Independent.weighted_nil =>
            return false

define full(x : String, y : String) : Bool !{} =
    let goals <- Full.goals([x, y], Full.weighted_nil)
    case goals
        Full.weighted_cons(_, yes, _) =>
            return yes
        Full.weighted_nil =>
            return false
```

## Direction and order

In changing from a right to a left difference, we also change which side of the
coproduct contains the subtrahend. Reversing the coproduct alone should thus
fail. We can also ask whether adding interaction in `Full` licenses free exchange
of the factors of a product.

```qvr
test "coapplication has a direction even without interaction" =
    expect independent("pq", "dual")
    expect independent("other", "left")
    expect not independent("pq", "flipped")
    expect not full("pq", "swap")
```

## Four contrasts

A pair that yields a proof in both `Full` and `Independent` would test only
inferences available without interaction. These cases succeed with interaction
and fail when we remove the interaction rules.

```qvr
test "all four Grishin distributives have the same product to coproduct premise" =
    expect full("left1", "a")
    expect full("left2", "b")
    expect full("right1", "c")
    expect full("right2", "d")
    expect not independent("left1", "a")
    expect not independent("left2", "b")
    expect not independent("right1", "c")
    expect not independent("right2", "d")
```
