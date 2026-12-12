# Lexical tests for discontinuity

Two grammars defined using [the displacement chart](../displacement.qvr.md)
require equal numbers of *a*, *b*, and *c*, and only one requires three
contiguous blocks. In a third grammar we keep the two parts of a discontinuous
expression at the same positions and vary whether it serves as the functor or
the argument.

## Three equal blocks

A, B, and C each have sort one. The first entry for *b* combines with J on its
left. Adding *c* and then *a* yields a₁ + 1 + b₁ + c₁ of type A. The second
entry for *b* lets us insert another *b* at the separator and leaves a separator
for the next step. The local rule takes A ⊙ I as the goal. See [Morrill and
Valentín (2010, §4, (7))](https://aclanthology.org/W10-4406/).

```qvr
import tlg.displacement as D
import std.semiring

object Word : FinSet 16

deduction Blocks[W = std.semiring.Boolean] : Word -> Word [start=S, depth=16]
    extends D.OneSeparator
    atoms A, B, C, a, b, c
    rule final_product : span(I, J, Wrap(A, Unit)) |- span(I, J, S)
    lexicon
        "a" : Fwd(A, C) = a
        "b" : Bwd(B, Sep) = b
        "b" : Bwd(Infix(B, A), Sep) = b
        "c" : Bwd(C, B) = c

define blocks[n : Nat](words : String[Fin n]) : Bool !{} =
    let goals <- Blocks.goals(words, Blocks.weighted_nil)
    case goals
        Blocks.weighted_cons(_, yes, _) =>
            return yes
        Blocks.weighted_nil =>
            return false
```

The base case gives *abc*, and one recursive step gives *aabbcc*. The strings
*abcabc* and *bac* preserve the counts while disrupting the block order. The
string *aabcc* preserves the order but has one too few occurrences of *b*.

```qvr
test "the inner b fills the separator left by the recursive block" =
    expect blocks(n=3, words=["a", "b", "c"])
    expect blocks(n=6, words=["a", "a", "b", "b", "c", "c"])
    expect not blocks(n=6, words=["a", "b", "c", "a", "b", "c"])
    expect not blocks(n=5, words=["a", "a", "b", "c", "c"])
    expect not blocks(n=3, words=["b", "a", "c"])
```

## Mix

The grammar of §4 (9) assigns one occurrence of *a* to the initial state A. The
remaining entries take us from A to B, from B to S, and from S back to A. Thus a
path from the seed to S consumes equal positive numbers of *a*, *b*, and *c*,
regardless of their order in the input. The [permutation
chart](../displacement.qvr.md#permutation-closure) tests whether such a path
exists.

```qvr
deduction Mixed[W = std.semiring.Boolean] : Word -> Word [start=S, depth=16]
    extends D.PermutationClosure
    atoms A, B, a, b, c
    lexicon
        "a" : Seed(A) = a
        "a" : Insert(A, S) = a
        "b" : Insert(B, A) = b
        "c" : Insert(S, B) = c

define mixed[n : Nat](words : String[Fin n]) : Bool !{} =
    let goals <- Mixed.goals(words, Mixed.weighted_nil)
    case goals
        Mixed.weighted_cons(_, yes, _) =>
            return yes
        Mixed.weighted_nil =>
            return false
```

Appendix B gives a derivation of *accbab*. Both *caa* and *accbbb* have a length
compatible with a complete path, but neither contains the required number of
occurrences of each letter.

```qvr
test "the Mix grammar consumes every occurrence exactly once" =
    expect mixed(n=3, words=["c", "b", "a"])
    expect mixed(n=6, words=["a", "c", "c", "b", "a", "b"])
    expect not mixed(n=3, words=["c", "a", "a"])
    expect not mixed(n=6, words=["a", "c", "c", "b", "b", "b"])
```

## Split lexical entries

In *left Kim right* and *A inside B*, one word intervenes between the two parts
of a discontinuous expression. The pair `left ... right` takes the intervening N
as its argument, whereas the pair `A ... B` serves as the argument of *inside*.

```qvr
deduction Idiom[W = std.semiring.Boolean] : Word -> Word [start=S, depth=16]
    extends D.SplitLexicon, D.Intercalation
    atoms N, start_word, end_word, name, noun, middle, distractor
    lexicon
        "left" : Initial(Extract(S, N)) = start_word
        "right" : Final(Extract(S, N)) = end_word
        "Kim" : N = name
        "A" : Initial(noun) = start_word
        "B" : Final(noun) = end_word
        "inside" : Infix(S, noun) = middle
        "other" : noun = distractor

define idiom(words : String[Fin 3]) : Bool !{} =
    let goals <- Idiom.goals(words, Idiom.weighted_nil)
    case goals
        Idiom.weighted_cons(_, yes, _) =>
            return yes
        Idiom.weighted_nil =>
            return false
```

Substituting *other* for *Kim* changes the category in the gap. Moving *Kim* to
the left edge preserves its category but puts it outside the gap. Combining
*left* with *B* pairs halves with different lexical labels.

```qvr
test "extraction wraps an argument and infixation wraps the functor" =
    expect idiom(words=["left", "Kim", "right"])
    expect idiom(words=["A", "inside", "B"])
    expect not idiom(words=["left", "other", "right"])
    expect not idiom(words=["Kim", "left", "right"])
    expect not idiom(words=["left", "inside", "B"])
```
