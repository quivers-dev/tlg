# Lexical tests for discontinuity

The languages $\lbrace a^n b^n c^n \mid n \geq 1\rbrace$ and MIX, the set of strings with
equal numbers of *a*, *b*, and *c* in any order, are standard tests of a
formalism's capacity beyond the
[context-free](https://en.wikipedia.org/wiki/Context-free_grammar) languages:
neither is context-free, and the first requires three dependencies to be kept
in step while the second requires them to be freed from order altogether.
[Morrill & Valentín (2010, §4)](https://aclanthology.org/W10-4406/) give displacement grammars for both.

We define the two grammars using [the displacement
chart](../displacement.qvr.md). Both require equal numbers of *a*, *b*, and
*c*, and only one requires three contiguous blocks. In a third grammar we keep
the two parts of a discontinuous expression at the same positions and vary
whether it serves as the functor or the argument.

## Three equal blocks

The atoms $A$, $B$, and $C$ each have sort one. The grammar of
[Morrill & Valentín (2010, §4, (7))](https://aclanthology.org/W10-4406/) assigns

$$
a : A/C, \qquad b : J \backslash B, \qquad b : J \backslash (A \downarrow B), \qquad c : B \backslash C,
$$

where $J$ is the discontinuous unit, written `Sep`. The first entry for *b*
combines with $J$ on its left to give a $B$ with a separator before it. Adding
*c* and then *a* yields the string $a + 1 + b + c$ of type $A$. The second
entry for *b* is inserted into an $A$ at its separator and leaves a separator
of its own for the next step, so each round adds one *a*, one *b*, and one *c*
in their respective blocks. The local rule takes $A \odot I$ as the goal,
closing the last separator.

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

The grammar of [Morrill & Valentín (2010, §4, (9))](https://aclanthology.org/W10-4406/) assigns one
occurrence of *a* to the initial state $A$. The remaining entries take us from
$A$ to $B$, from $B$ to $S$, and from $S$ back to $A$:

$$
A \xrightarrow{\ b\ } B \xrightarrow{\ c\ } S \xrightarrow{\ a\ } A.
$$

Thus a path from the seed to $S$ consumes equal positive numbers of *a*, *b*,
and *c*, regardless of their order in the input. The [permutation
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

Appendix B of the same paper gives a derivation of *accbab*. Both *caa* and
*accbbb* have a length compatible with a complete path, but neither contains
the required number of occurrences of each letter.

```qvr
test "the Mix grammar consumes every occurrence exactly once" =
    expect mixed(n=3, words=["c", "b", "a"])
    expect mixed(n=6, words=["a", "c", "c", "b", "a", "b"])
    expect not mixed(n=3, words=["c", "a", "a"])
    expect not mixed(n=6, words=["a", "c", "c", "b", "b", "b"])
```

## Split lexical entries

In *left Kim right* and *A inside B*, one word intervenes between the two parts
of a discontinuous expression. The pair *left ... right* has the extract type
$S \uparrow N$ and takes the intervening $N$ as its argument, whereas the pair
*A ... B* has an atomic type and serves as the argument of *inside*, whose type
is the infix $\mathit{noun} \downarrow S$.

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

The three grammars exercise the rules of the lexical chart with one open
separator. The [conformance tests](conformance.qvr.md#sorted-displacement) check
proofs at sort two, where the index of the separator matters, with the
[hypersequent checker](../hypersequent.qvr.md).

## References

- Morrill, G., & Valentín, O. (2010). On calculus of displacement. In *Proceedings of the 10th International Workshop on Tree Adjoining Grammar and Related Frameworks (TAG+10)* (pp. 45-52). Linguistic Department, Yale University. <https://aclanthology.org/W10-4406/>
