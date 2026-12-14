# Testing Lambek–Grishin interaction

A test of a rule should fail when the rule is removed. For the
[interaction rules](../grishin.qvr.md#interaction) of the Lambek–Grishin
calculus this takes some care, since a sentence built from the residuated
connectives alone is derivable with or without them. The residuated connectives
suffice, for instance, to derive *someone loves everyone* with the lexical
assignments below. To test interaction, we thus use sequents containing a
coproduct as well as a product, and we compare two grammars that share a
lexicon and differ only in whether they include the four rules.

## Two quantified arguments

The lexical assignments give both *someone* and *everyone* the product of a
determiner and a noun, $(np/n) \otimes n$. The category of *loves*,
$(np \backslash s)/np$, seeks an object on its right and a subject on its left,
so that *someone loves everyone* is derivable and *someone everyone loves* is
not. The relative scope of the two quantifiers depends on how the derivation is
interpreted ([Kokke, 2017, §5](https://doi.org/10.48550/arXiv.1709.00728)), which the chart does not address.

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

To test an entailment $A \vdash B$ directly, the extension of
[`Coresiduation`](../grishin.qvr.md#coresiduation) below assigns the first
input token the antecedent and the second the succedent. The span can complete
only if this antecedent entails that succedent.

```qvr
deduction signature Query
    extends G.Coresiduation
    atoms P, Q, R, Given, Target, query
    rule combine : span(I, K, Given(A)), span(K, J, Target(B)) |- query(I, J, A, B)
    rule seek : query(I, J, A, B) |- need(A, B)
    rule accept : query(I, J, A, B), done(A, B) |- span(I, J, S)
```

## A common premise

Let $A = P$, $B = Q$, $C = (P \otimes Q) \oslash R$, and $D = R$. By
coresiduation, proving $A \otimes B \vdash C \oplus D$ reduces to proving
$C \vdash C$:

$$
P \otimes Q \vdash ((P \otimes Q) \oslash R) \oplus R
\quad\iff\quad
(P \otimes Q) \oslash R \vdash (P \otimes Q) \oslash R.
$$

The premise shared by the four interaction rules is thus derivable in both
grammars. Pairing `left1`, `left2`, `right1`, and `right2` with `a`, `b`, `c`,
and `d`, respectively, gives us the conclusions of the four rules applied to
this premise: $C\thinspace ⦸\thinspace A \vdash D/B$, $C\thinspace ⦸\thinspace B \vdash A \backslash D$,
$B \oslash D \vdash A \backslash C$, and $A \oslash D \vdash C/B$.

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

Both grammars use the same lexical assignments. `Independent` has the two
families of connectives without interaction, and `Full` adds all four
interaction rules. Each deduction generates its own goal type, so a different
function extracts each answer.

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
fail, and it does: $P \otimes Q \vdash R \oplus ((P \otimes Q) \oslash R)$ is
not derivable. We can also ask whether adding interaction in `Full` licenses
free exchange of the factors of a product. It does not, since
$P \otimes Q \vdash Q \otimes P$ remains underivable.

```qvr
test "coapplication has a direction even without interaction" =
    expect independent("pq", "dual")
    expect independent("other", "left")
    expect not independent("pq", "flipped")
    expect not full("pq", "swap")
```

## Four contrasts

A pair that yields a proof in both `Full` and `Independent` would test only
inferences available without interaction. Each of the four cases below succeeds
with interaction and fails when we remove the interaction rules, and so each
of the four conclusions depends on interaction.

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

The four contrasts establish that each interaction rule is present and that it
is needed. They do not bear on the scope readings that motivate the calculus,
which depend on an interpretation of proofs that the
[chart](../grishin.qvr.md#lexical-hypotheses) does not compute.

## References

- Kokke, W. (2017). Formalising type-logical grammars in Agda. *arXiv*. [doi:10.48550/arXiv.1709.00728](https://doi.org/10.48550/arXiv.1709.00728)
