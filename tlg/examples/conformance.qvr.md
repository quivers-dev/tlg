# Sequent and interpretation tests

A positive test of a calculus is weak evidence on its own. Reversing two words
can leave a sentence derivable for a different reason, and a prover that
accepted every sequent would pass every positive test. To isolate the
contribution of a particular inference, each section below thus states a
contrast: we vary a premise, an order, a modality, or a structural permission,
and require the result to change.

For each positive result, `proved` requires a certificate returned by search
that passes the [proof checker](../proof.qvr.md). For each negative result we
require `Refuted`, which reports an exhausted search, or `Invalid`, which
reports a query outside the signature, and we distinguish the two. The sections
follow the order of the modules: the [cut-free rules](../rules.qvr.md) and
their structural variants, certificates, the
[semantic interpretation](../semantics.qvr.md), the
[labeled calculus](../discontinuity.qvr.md), and the
[displacement checker](../hypersequent.qvr.md). [The lexicon
tests](lexicons.qvr.md) make related comparisons with fixed lexical assignments.

## Initial sequents

An atomic identity $a \vdash a$ in $\mathbf{NL}$ closes the proof, and it is
the only step available at that sequent. If search returns a certificate, we
check it against the rules of the calculus. Otherwise, the result distinguishes
an ill-formed sequent, a search that exhausted its alternatives, and one that
exhausted its contraction budget.

```qvr
import std.data as D
import categorial as C
import categorial.notation as N
import grammar.features as F
import tlg.structure as T
import tlg.rules as R
import tlg.proof as P
import tlg.semantics as S
import tlg.discontinuity as G
import tlg.hypersequent as H
import std.syntax.lambda as L
open T
open notation N.Connectives
open notation N.Lambek

test "the initial sequent is licensed" =
    let a = C.Atom("a")
    expect R.steps(calc=NL, s=Entails(Hyp(a), a)) == D.Cons(R.Identity, D.Nil)
    expect P.prove(calc=NL, s=Entails(Hyp(a), a)) == P.Proved(P.Close)

define witnessed(calc : Calculus, s : Sequent, limit : Int) : Bool !{} =
    let result <- P.search(calc, s, limit)
    case result
        P.Proved(proof) =>
            let ok <- P.check(calc, s, proof)
            return ok
        _ =>
            return false

define proved(calc : Calculus, s : Sequent) : Bool !{} =
    witnessed(calc, s, 0)
```

## Residuation

Rightward application, $a/b \circ b \vdash a$, requires a constituent of
category $b$ to the right of $a/b$. Reversing these constituents tests their
order. Substituting another category while leaving the position fixed tests the
argument requirement.

```qvr
test "application checks direction and consumes exactly one argument" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let f = Hyp(C.Over(a, b))
    let g = Hyp(C.Under(a, b))
    expect proved(calc=NL, s=Entails(Combine(C.Plain, f, Hyp(b)), a))
    expect proved(calc=NL, s=Entails(Combine(C.Plain, Hyp(b), g), a))
    expect P.prove(calc=NL, s=Entails(Combine(C.Plain, Hyp(b), f), a)) == P.Refuted
    expect P.prove(calc=NL, s=Entails(Combine(C.Plain, g, Hyp(b)), a)) == P.Refuted
    expect P.prove(calc=NL, s=Entails(Combine(C.Plain, f, Hyp(a)), a)) == P.Refuted
```

Both liftings in [Lambek (1958, §6, IV)](https://doi.org/10.1080/00029890.1958.11989160),

$$
a \vdash b/(a \backslash b) \qquad\text{and}\qquad a \vdash (b/a) \backslash b,
$$

require us to introduce a hypothetical argument, though neither requires
association. The direction of the inner division determines whether the
hypothesis can combine with the original argument, as we can see by reversing
that division in the first lifting: $a \vdash b/(b/a)$ is refuted.

```qvr
test "both type liftings require hypothetical reasoning even in NL" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    expect proved(calc=NL, s=Entails(Hyp(a), C.Over(b, C.Under(b, a))))
    expect proved(calc=NL, s=Entails(Hyp(a), C.Under(b, C.Over(b, a))))
    expect P.prove(calc=NL, s=Entails(Hyp(a), C.Over(b, C.Over(b, a)))) == P.Refuted
```

To compose $a/b$ with $b/c$, the hypothetical $c$ must combine first with
$b/c$. Association makes these constituents sisters while preserving the order
of the two functors. Reversing their order requires another structural rule.
The [lexical composition example](lexicons.qvr.md#isolating-association) asks
how this matters for a word that takes the resulting constituent.

```qvr
test "association licenses harmonic composition without changing order" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let c = C.Atom("c")
    let f = Hyp(C.Over(a, b))
    let g = Hyp(C.Over(b, c))
    let s = Entails(Combine(C.Plain, f, g), C.Over(a, c))
    let assoc = With(Associate(C.Plain), NL)
    expect P.prove(calc=NL, s=s) == P.Refuted
    expect proved(calc=assoc, s=s)
    expect P.prove(calc=assoc, s=Entails(Combine(C.Plain, g, f), C.Over(a, c))) == P.Refuted
```

## Products and structure

If we allow only association, the factors must retain their order, whereas if we
allow only exchange, the tree must retain its unordered structure. We test each
prediction by varying the property that the rule preserves:
$(a \bullet b) \bullet c \vdash a \bullet (b \bullet c)$ holds with association
and fails with exchange alone, and $a \bullet b \vdash b \bullet a$ shows the
opposite pattern. In the product-free fragment we also need to rule out the use
of product in an identity.

```qvr
test "product respects association and permutation independently" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let c = C.Atom("c")
    let pair = C.Times(a, b)
    let rebracket = Entails(Hyp(C.Times(pair, c)), C.Times(a, C.Times(b, c)))
    let permute = Entails(Hyp(pair), C.Times(b, a))
    let assoc = With(Associate(C.Plain), NL)
    let nlp = With(Exchange(C.Plain), NL)
    expect P.prove(calc=NL, s=rebracket) == P.Refuted
    expect proved(calc=assoc, s=rebracket)
    expect P.prove(calc=assoc, s=permute) == P.Refuted
    expect proved(calc=nlp, s=permute)
    expect P.prove(calc=nlp, s=rebracket) == P.Refuted
    expect P.prove(calc=With(ProductFree, assoc), s=Entails(Hyp(pair), pair)) == P.Invalid
```

## Empty antecedents

A single word of category $(a \backslash a) \backslash b$ can yield $b$ by
application only if its argument $a \backslash a$ can be proved from the empty
antecedent. This tests whether the [calculus admits an empty
subproof](../structure.qvr.md#an-empty-proof-obligation), even when the goal has
a nonempty antecedent. The product example checks whether a left factor can
likewise follow from an empty antecedent.

```qvr
test "ordinary L refuses empty hypotheses even inside a nonempty goal" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let l = With(Associate(C.Plain), NL)
    let star = With(AllowEmpty, l)
    let empty_goal = Entails(Empty, C.Under(a, a))
    let nested = Entails(Hyp(C.Under(b, C.Under(a, a))), b)
    expect P.prove(calc=l, s=empty_goal) == P.Invalid
    expect proved(calc=star, s=empty_goal)
    expect P.prove(calc=l, s=nested) == P.Refuted
    expect proved(calc=star, s=nested)
    expect proved(calc=star, s=Entails(Hyp(a), C.Times(C.Over(b, b), a)))
```

Adding `AllowEmpty` licenses empty antecedents, while adding `WithUnit` also
makes the unit available as a formula. If we could discard an arbitrary word in
proving the unit, a single atomic hypothesis would suffice, and
$a \vdash \mathbf{1}$ would be derivable. It is refuted, a prediction we can
check independently of what follows from the empty antecedent.

```qvr
test "the multiplicative unit and the empty antecedent are independent options" =
    let a = C.Atom("a")
    let l = With(Associate(C.Plain), NL)
    let unital = With(WithUnit, l)
    let sequent = Entails(Empty, C.One)
    expect P.prove(calc=With(AllowEmpty, l), s=sequent) == P.Invalid
    expect proved(calc=unital, s=sequent)
    expect proved(calc=unital, s=Entails(Hyp(C.Times(C.One, a)), a))
    expect proved(calc=unital, s=Entails(Hyp(a), C.Times(a, C.One)))
    expect P.prove(calc=unital, s=Entails(Hyp(a), C.One)) == P.Refuted
```

## Unary and binary modes

From the adjunction between $\Diamond$ and $\Box^{\downarrow}$ we obtain the
counit and the unit,

$$
\Diamond_m \Box_m^{\downarrow} A \vdash A \qquad\text{and}\qquad A \vdash \Box_m^{\downarrow} \Diamond_m A.
$$

Deriving either converse or using different modes for the two modalities would
require further assumptions. The scope of the bracket also matters, as we can
see by enclosing either the entire application or just its argument
([Kuznetsov, 2017, §2](https://doi.org/10.48550/arXiv.1711.06361)).

```qvr
test "brackets protect boundaries and distinguish diamond from its right adjoint" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let m = C.Restricted("island")
    let n = C.Restricted("quote")
    let calc = With(UnaryMode(m), With(UnaryMode(n), With(Associate(C.Plain), NL)))
    let f = Hyp(C.Over(a, b))
    expect proved(calc=calc, s=Entails(Hyp(C.Diamond(m, C.Boxed(m, a))), a))
    expect proved(calc=calc, s=Entails(Hyp(a), C.Boxed(m, C.Diamond(m, a))))
    expect P.prove(calc=calc, s=Entails(Hyp(a), C.Diamond(m, C.Boxed(m, a)))) == P.Refuted
    expect P.prove(calc=calc, s=Entails(Hyp(C.Diamond(m, C.Boxed(n, a))), a)) == P.Refuted
    expect P.prove(calc=calc, s=Entails(Combine(C.Plain, f, Bracket(m, Hyp(b))), a)) == P.Refuted
    expect proved(calc=calc, s=Entails(Bracket(m, Combine(C.Plain, f, Hyp(b))), C.Diamond(m, a)))
    expect P.prove(calc=With(UnaryMode(n), NL), s=Entails(Hyp(C.Diamond(m, a)), C.Diamond(m, a))) == P.Invalid
```

Given a single link between two modes, [Hepple (1995, §5, rule
4)](https://doi.org/10.3115/976973.976992) predicts opposite directions of entailment for the indexed
product and a division of those modes: with `Link(j, i)` we have
$a \bullet_j b \vdash a \bullet_i b$ and $a \slash_i b \vdash a \slash_j b$, and neither
converse. We can further test the locality of a structural permission by asking
whether exchange in one mode licenses exchange in the other.

```qvr
test "hybrid linkage is directional for products and contravariant for division" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let i = C.Restricted("ordered")
    let j = C.Restricted("mobile")
    let mixed = With(BinaryMode(i), With(BinaryMode(j), With(Exchange(j), NL)))
    let linked = With(Link(j, i), mixed)
    let product = Entails(Hyp(C.Tensor(j, a, b)), C.Tensor(i, a, b))
    let lift = Entails(Hyp(C.Forward(i, a, b)), C.Forward(j, a, b))
    expect P.prove(calc=mixed, s=product) == P.Refuted
    expect proved(calc=linked, s=product)
    expect proved(calc=linked, s=lift)
    expect P.prove(calc=linked, s=Entails(Hyp(C.Tensor(i, a, b)), C.Tensor(j, a, b))) == P.Refuted
    expect P.prove(calc=linked, s=Entails(Hyp(C.Forward(j, a, b)), C.Forward(i, a, b))) == P.Refuted
    expect P.prove(calc=mixed, s=Entails(Hyp(C.Tensor(i, a, b)), C.Tensor(i, b, a))) == P.Refuted
```

If exchange requires a structural bracket and application in the new position
requires a box, then removing the bracket should prevent exchange. Retaining the
bracket and removing the box should allow exchange but prevent application.

```qvr
test "only marked structural subtrees may cross the controlled boundary" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let m = C.Restricted("move")
    let calc = marked_exchange(C.Plain, m, With(UnaryMode(m), NL))
    let f = Hyp(C.Over(a, b))
    expect proved(calc=calc, s=Entails(Combine(C.Plain, Bracket(m, Hyp(C.Boxed(m, b))), f), a))
    expect P.prove(calc=calc, s=Entails(Combine(C.Plain, Hyp(b), f), a)) == P.Refuted
    expect P.prove(calc=calc, s=Entails(Combine(C.Plain, Bracket(m, Hyp(b)), f), a)) == P.Refuted
```

## Checking the weighted fragment

Of the three [weighted control rules](../multimodal.qvr.md#a-marked-gap), the
first follows from the counit, which allows a rightward functor to take a marked
argument on its right. For a leftward functor, the bracket must also cross a
sister. In the composition case, reassociation makes the second functor the
sister that the bracket must cross.

We express each rule as a sequent using the [shared Lambek
notation](https://github.com/quivers-dev/categorial/blob/main/categorial/notation.qvr.md),
in which the argument of a leftward slash occurs first. If crossing depends on
both the movement postulate and the mark, removing either should block crossed
composition.

```qvr
test "the weighted control rules have distinct structural premises" =
    let m = C.Restricted("move")
    let base = With(UnaryMode(m), With(Associate(C.Plain), NL))
    let before = Fork(C.Plain, Mark(m, Slot(0)), Slot(1))
    let after = Fork(C.Plain, Slot(1), Mark(m, Slot(0)))
    let mobile = With(Postulate(after, before), base)
    let f = Hyp(N.category([| "A" / "B" |]))
    let g = Hyp(N.category([| "A" \ "C" |]))
    let left = Hyp(N.category([| "B" \ "A" |]))
    let hole = C.Diamond(m, C.Boxed(m, C.Atom("B")))
    let target = C.Over(C.Atom("A"), hole)
    let combined = Combine(C.Plain, f, g)
    let crossing = Entails(combined, C.Over(C.Atom("C"), hole))
    expect proved(calc=base, s=Entails(f, target))
    expect P.prove(calc=base, s=Entails(left, target)) == P.Refuted
    expect proved(calc=mobile, s=Entails(left, target))
    expect P.prove(calc=base, s=crossing) == P.Refuted
    expect proved(calc=mobile, s=crossing)
    expect P.prove(calc=mobile, s=Entails(combined, C.Over(C.Atom("C"), C.Atom("B")))) == P.Refuted
```

## Additive and multiplicative branching

A single occurrence of $a$ can establish both conjuncts of $a \wedge a$, though
it cannot establish both factors of $a \bullet a$ in a linear calculus. The
corresponding requirement for a disjunction in the antecedent is that the goal
follow whichever disjunct we substitute
([Kuznetsov & Okhotin, 2017, Fig. 6](https://doi.org/10.18653/v1/W17-3414)).

```qvr
test "the additives share context and product splits it" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let calc = With(Additives, With(Associate(C.Plain), NL))
    expect proved(calc=calc, s=Entails(Hyp(a), C.Meet(a, a)))
    expect proved(calc=calc, s=Entails(Hyp(C.Meet(a, b)), b))
    expect proved(calc=calc, s=Entails(Hyp(b), C.Join(a, b)))
    expect proved(calc=calc, s=Entails(Hyp(C.Join(a, b)), C.Join(b, a)))
    expect P.prove(calc=calc, s=Entails(Hyp(C.Join(a, b)), a)) == P.Refuted
    expect P.prove(calc=calc, s=Entails(Hyp(a), C.Meet(a, b))) == P.Refuted
    expect P.prove(calc=calc, s=Entails(Hyp(a), C.Times(a, a))) == P.Refuted
    expect P.prove(calc=NL, s=Entails(Hyp(a), C.Join(a, b))) == P.Invalid
```

## Structural changes in resource count

Expansion allows us to identify identical sisters, whereas weakening allows us to
discard a sister on the designated side even when the two differ. Proving
$a \bullet a$ from $a$ requires a second copy of $a$. Since contraction licenses
this step, a search with a contraction budget of zero must return `Incomplete`
for this query, and a budget of one suffices.

```qvr
test "weakening, expansion and contraction act in their declared directions" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let sequent = Entails(Combine(C.Plain, Hyp(a), Hyp(b)), a)
    let repeat = Entails(Combine(C.Plain, Hyp(a), Hyp(a)), a)
    let copy = Entails(Hyp(a), C.Times(a, a))
    let contraction = With(Contract(C.Plain), NL)
    expect P.prove(calc=NL, s=sequent) == P.Refuted
    expect proved(calc=With(Weaken(C.Right, C.Plain), NL), s=sequent)
    expect P.prove(calc=With(Weaken(C.Left, C.Plain), NL), s=sequent) == P.Refuted
    expect P.prove(calc=With(Expand(C.Plain), NL), s=sequent) == P.Refuted
    expect proved(calc=With(Expand(C.Plain), NL), s=repeat)
    expect P.prove(calc=contraction, s=copy) == P.Incomplete
    expect witnessed(calc=contraction, s=copy, limit=1)
    expect P.search(calc=contraction, s=copy, contractions=-1) == P.Invalid
```

## A certificate written by hand

The certificate proves $b$ from $b$ in the first premise and $a$ from $a$ in the
second. Varying the goal tests whether the certificate is valid for that
sequent. Varying the number of premises tests whether it instantiates the rule.

```qvr
test "a changed goal or a fabricated subproof fails replay" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let rule = R.Premises(R.DivisionL(C.Right, Here), Entails(Hyp(b), b), Entails(Hyp(a), a))
    let proof = P.Split(rule, P.Close, P.Close)
    let antecedent = Combine(C.Plain, Hyp(C.Over(a, b)), Hyp(b))
    expect P.check(calc=NL, s=Entails(antecedent, a), proof=proof)
    expect not P.check(calc=NL, s=Entails(antecedent, b), proof=proof)
    expect not P.check(calc=NL, s=Entails(antecedent, a), proof=P.Apply(rule, P.Close))
```

## From a proof to a lambda term

A lexical assignment consisting of one free variable at index zero gives the
[interpretation of lifting](../semantics.qvr.md#logical-steps) a variable that
must remain free under abstraction. The new binder thus shifts this variable to
index one, and the reading of $a \vdash b/(a \backslash b)$ is
$\lambda k.\thinspace k\thinspace x$. The interpreter also checks that the lexical assignment
includes a term for the sole hypothesis.

```qvr
define read_proof(calc : Calculus, s : Sequent, terms : D.List[L.Lambda.Term]) : D.Option[L.Lambda.Term] !{} =
    let result <- P.prove(calc, s)
    case result
        P.Proved(p) =>
            let reading <- S.meaning(calc, s, p, terms)
            return reading
        _ =>
            return D.None

test "division introduction shifts free variables before abstraction" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let lifted = Entails(Hyp(a), C.Over(b, C.Under(b, a)))
    let x = L.Lambda.Term.var(0)
    let y = L.Lambda.Term.var(1)
    expect read_proof(calc=NL, s=lifted, terms=D.Cons(x, D.Nil)) == D.Some(L.Lam(L.App(x, y)))
    expect read_proof(calc=NL, s=lifted, terms=D.Nil) == D.None
```

The variable we abstract over in a proof of composition serves as the argument
of $g$, whose result in turn serves as the argument of $f$, giving
$\lambda x.\thinspace f\thinspace (g\thinspace x)$. We can check both dependencies by comparing the
entire term, including the position of the binder.

```qvr
test "composition binds the argument of the second function" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let c = C.Atom("c")
    let fs = Hyp(C.Over(a, b))
    let gs = Hyp(C.Over(b, c))
    let s = Entails(Combine(C.Plain, fs, gs), C.Over(a, c))
    let f = L.Const("f", L.Unknown("f"))
    let g = L.Const("g", L.Unknown("g"))
    let x = L.Lambda.Term.var(0)
    expect read_proof(calc=With(Associate(C.Plain), NL), s=s, terms=D.Cons(f, D.Cons(g, D.Nil))) == D.Some(L.Lam(L.App(f, L.App(g, x))))
```

## A medial gap

In adapting [Hepple (1994, p. 1238, (6))](https://doi.org/10.3115/991250.991353) to the clause level, we
let the transitive predicate combine first with its object and then with an
adjective. The object hypothesis thus occurs between its governor and the
adjective, precluding abstraction by either ordinary division. Extraction
discharges it and yields the type $s \uparrow np$.

```qvr
test "a discharged gap can be medial, an ordinary slash cannot" =
    let np = C.Atom("np")
    let s = C.Atom("s")
    let adj = C.Atom("adj")
    let verb = C.Over(C.Over(C.Under(s, np), adj), np)
    let clause = G.Use(G.Use(G.Use(G.Assume(1, verb), G.Assume(3, np)), G.Assume(2, adj)), G.Assume(0, np))
    let goal = C.Forward(C.Restricted("tlg.gap"), s, np)
    let expected = G.Labeled(goal, D.Cons(G.Token(0, np), D.Cons(G.Token(1, verb), D.Cons(G.Token(2, adj), D.Nil))))
    expect G.infer(p=G.Abstract(G.Extraction, 3, clause)) == D.Some(expected)
    expect G.infer(p=G.Abstract(G.Prefixation, 3, clause)) == D.None
    expect G.infer(p=G.Abstract(G.Suffixation, 3, clause)) == D.None
```

Discharging the intervening argument brings the two halves of the split resource
into contact, so the calculus can replace them by the original resource.
Infixation allows us to discharge the peripheral pieces together, whereas a
single split marker is insufficient as a whole occurrence (p. 1237, Σ.8–11). See
the [definitions of extraction and
infixation](../discontinuity.qvr.md#abstraction).

```qvr
test "complementary markers rejoin only when their contents are adjacent" =
    let x = C.Atom("x")
    let y = C.Atom("y")
    let m = C.Restricted("tlg.gap")
    let e = C.Forward(m, x, y)
    let i = C.Backward(m, x, y)
    let raise = C.Backward(m, x, e)
    let gap = G.Use(G.Assume(1, e), G.Assume(2, y))
    let inserted = G.Use(G.Assume(1, i), G.Assume(2, y))
    let left = G.Initial(D.Cons(G.Token(1, e), D.Nil))
    let right = G.Final(D.Cons(G.Token(1, e), D.Nil))
    let split = G.Labeled(x, D.Cons(left, D.Cons(G.Token(2, y), D.Cons(right, D.Nil))))
    expect G.infer(p=gap) == D.Some(split)
    expect G.infer(p=G.Abstract(G.Infixation, 1, gap)) == D.Some(G.Labeled(raise, D.Cons(G.Token(2, y), D.Nil)))
    expect G.infer(p=G.Abstract(G.Extraction, 2, gap)) == D.Some(G.Labeled(e, D.Cons(G.Token(1, e), D.Nil)))
    expect G.infer(p=G.Abstract(G.Extraction, 1, gap)) == D.None
    expect G.infer(p=G.Abstract(G.Infixation, 2, inserted)) == D.Some(G.Labeled(i, D.Cons(G.Token(1, i), D.Nil)))
    expect G.infer(p=G.Abstract(G.Infixation, 1, inserted)) == D.None
```

For product elimination the two assumptions must be adjacent and occur in the
order of the factors. The other cases ask whether an abstraction retains a free
resource and whether an application uses distinct occurrences whose categories
satisfy the argument requirement.

```qvr
test "a labeled proof tracks occurrences, discharges and product substitution" =
    let x = C.Atom("x")
    let y = C.Atom("y")
    let f = C.Over(x, y)
    let pair = C.Times(f, y)
    let body = G.Use(G.Assume(1, f), G.Assume(2, y))
    let source = G.Assume(3, pair)
    expect G.infer(p=G.Unpack(source, 1, 2, body)) == D.Some(G.Labeled(x, D.Cons(G.Token(3, pair), D.Nil)))
    expect G.infer(p=G.Unpack(source, 2, 1, body)) == D.None
    expect G.infer(p=G.Pair(G.Assume(1, f), G.Assume(2, y))) == D.Some(G.Labeled(pair, D.Cons(G.Token(1, f), D.Cons(G.Token(2, y), D.Nil))))
    expect G.infer(p=G.Abstract(G.Prefixation, 2, body)) == D.Some(G.Labeled(f, D.Cons(G.Token(1, f), D.Nil)))
    expect G.infer(p=G.Abstract(G.Suffixation, 1, body)) == D.Some(G.Labeled(C.Under(x, f), D.Cons(G.Token(2, y), D.Nil)))
    expect G.infer(p=G.Abstract(G.Extraction, 1, G.Assume(1, f))) == D.None
    expect G.infer(p=G.Use(G.Assume(1, f), G.Assume(1, y))) == D.None
    expect G.infer(p=G.Use(G.Assume(1, f), G.Assume(2, x))) == D.None
    expect G.infer(p=G.Assume(1, C.One)) == D.None
```

## The boundary of the formula language

Since `Forward(Plain, a, b)` and `Over(a, b)` represent the same category,
identity should relate the two. A new mode requires a declaration even when it
could first appear in a premise introduced by a structural rule.

```qvr
test "plain notational variants normalize and undeclared modes stay unavailable" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let m = C.Restricted("i")
    let s = Entails(Hyp(C.Forward(C.Plain, a, b)), C.Over(a, b))
    expect P.prove(calc=NL, s=s) == P.Proved(P.Close)
    expect P.prove(calc=With(Link(C.Plain, m), NL), s=s) == P.Invalid
    expect P.prove(calc=With(Contract(m), NL), s=s) == P.Invalid
    expect P.prove(calc=NL, s=Entails(Hyp(C.Forward(m, a, b)), C.Forward(m, a, b))) == P.Invalid
```

## Proof interpretations beyond application

Eliminating a product and exchanging the factors should reverse the order of the
two projections, so that $a \bullet b \vdash b \bullet a$ reads a term $u$ as
$\langle \pi_2 u, \pi_1 u \rangle$. A meet on the left gives access to one
projection, while a meet on the right allows both premises to use the same
assignment. For the unit axiom the empty assignment yields the designated unit
reading.

```qvr
test "product, exchange and meet preserve lexical assignments" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let pair = C.Times(a, b)
    let s = Entails(Hyp(pair), C.Times(b, a))
    let u = L.Const("u", L.Unknown("p"))
    let v = L.Const("v", L.Unknown("q"))
    expect read_proof(calc=With(Exchange(C.Plain), NL), s=s, terms=D.Cons(u, D.Nil)) == D.Some(L.Pair(L.Snd(u), L.Fst(u)))
    expect read_proof(calc=With(Additives, NL), s=Entails(Hyp(C.Meet(a, b)), b), terms=D.Cons(u, D.Nil)) == D.Some(L.Snd(u))
    expect read_proof(calc=With(Additives, NL), s=Entails(Hyp(b), C.Meet(b, b)), terms=D.Cons(v, D.Nil)) == D.Some(L.Pair(v, v))
    expect read_proof(calc=With(WithUnit, NL), s=Entails(Empty, C.One), terms=D.Nil) == D.Some(L.Lam(L.Lambda.Term.var(0)))
```

When two occurrences assigned the same category have different lexical meanings,
the expansion proof is syntactically valid, but [interpreting the structural
step](../semantics.qvr.md#structural-steps) requires the two terms to agree. A
weakening proof uses only the meaning on the retained side.

```qvr
test "nonlinear rules track lexical equality and weakening" =
    let a = C.Atom("a")
    let x = L.Const("x", L.Unknown("e"))
    let y = L.Const("y", L.Unknown("e"))
    let s = Entails(Combine(C.Plain, Hyp(a), Hyp(a)), a)
    let expansion = With(Expand(C.Plain), NL)
    expect read_proof(calc=expansion, s=s, terms=D.Cons(x, D.Cons(x, D.Nil))) == D.Some(x)
    expect read_proof(calc=expansion, s=s, terms=D.Cons(x, D.Cons(y, D.Nil))) == D.None
    expect read_proof(calc=With(Weaken(C.Right, C.Plain), NL), s=s, terms=D.Cons(x, D.Cons(y, D.Nil))) == D.Some(x)
    expect read_proof(calc=With(Weaken(C.Left, C.Plain), NL), s=s, terms=D.Cons(x, D.Cons(y, D.Nil))) == D.Some(y)
```

## A local postulate

Adding a single directional postulate permits the marked constituent to move to
the other side. The resulting pair must have the meaning of the second
hypothesis first. We also test how [postulate
validation](../structure.qvr.md#checking-a-structural-postulate) handles an
undeclared mode, deletion of a resource, growth in structural depth, and a
repeated variable.

```qvr
test "a structural postulate can move a marked constituent across just one sibling" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let m = C.Restricted("mobile")
    let l = Fork(C.Plain, Mark(m, Slot(0)), Slot(1))
    let r = Fork(C.Plain, Slot(1), Mark(m, Slot(0)))
    let start = Combine(C.Plain, Bracket(m, Hyp(C.Boxed(m, a))), Hyp(b))
    let goal = Entails(start, C.Times(b, a))
    let base = With(UnaryMode(m), NL)
    let calc = With(Postulate(l, r), base)
    let f = L.Const("f", L.Unknown("e"))
    let g = L.Const("g", L.Unknown("e"))
    expect proved(calc=calc, s=goal)
    expect P.prove(calc=With(Postulate(r, l), base), s=goal) == P.Refuted
    expect P.prove(calc=With(Postulate(l, r), NL), s=goal) == P.Invalid
    expect P.prove(calc=With(Postulate(l, Slot(1)), base), s=goal) == P.Invalid
    expect P.prove(calc=With(Postulate(Slot(1), Mark(m, Slot(1))), base), s=goal) == P.Invalid
    expect P.prove(calc=With(Postulate(l, Fork(C.Plain, Slot(0), Slot(0))), base), s=goal) == P.Invalid
    expect read_proof(calc=calc, s=goal, terms=D.Cons(f, D.Cons(g, D.Nil))) == D.Some(L.Pair(g, f))
```

## Features and identity

A singular noun and a noun underspecified for number can agree, though their
categories differ. This difference suffices to block identity. Assigning both
singular and plural to the same noun yields an ill-formed category even if we
repeat it on both sides of the turnstile.

```qvr
test "compatible lexical features do not prove an identity" =
    let n = C.Atom("N")
    let sg = C.Featured("N", F.Feature("num", "sg", F.Empty))
    let bad = C.Featured("N", F.Feature("num", "sg", F.Feature("num", "pl", F.Empty)))
    expect C.matches(left=n, right=sg)
    expect P.prove(calc=NL, s=Entails(Hyp(sg), n)) == P.Refuted
    expect P.prove(calc=NL, s=Entails(Hyp(bad), bad)) == P.Invalid
```

## Disjunction readings

In introducing $a \vee b$ from $b$, the second injection binds two branch
continuations, shifting the original free variable by two. In a proof by cases
on $a \vee a$, both alternatives receive the identity continuation.

```qvr
test "the injection and case readings of additive disjunction bind the correct variables" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let calc = With(Additives, NL)
    let x = L.Lambda.Term.var(0)
    let z = L.Lambda.Term.var(2)
    let id = L.Lam(x)
    expect read_proof(calc=calc, s=Entails(Hyp(b), C.Join(a, b)), terms=D.Cons(x, D.Nil)) == D.Some(L.Lam(L.Lam(L.App(x, z))))
    expect read_proof(calc=calc, s=Entails(Hyp(C.Join(a, a)), a), terms=D.Cons(x, D.Nil)) == D.Some(L.App(L.App(x, id), id))
```

## Sorted displacement

Only the outer term in a wrap must have the designated separator ([Morrill &
Valentín, 2010, §2, (2)](https://aclanthology.org/W10-4406/)). Thus the two residuals of the same wrap can
have different sorts, here two and zero. With indices starting at one, neither
zero nor an index beyond the last separator is licit. An atomic sort must also
be nonnegative.

```qvr
test "discontinuous operations check the indexed outer separator" =
    let a = H.Atom("A", 2)
    let b = H.Atom("B", 0)
    let c = H.Atom("C", 1)
    let k = H.Wrap(2)
    let x = H.Product(k, a, b)
    let f = H.Divide(C.Right, k, c, b)
    let g = H.Divide(C.Left, k, c, a)
    expect H.sort(a=x) == 1
    expect H.sort(a=f) == 2
    expect H.sort(a=g) == 0
    expect H.sort(a=H.Product(H.Wrap(3), a, b)) == -1
    expect H.sort(a=H.Divide(C.Right, H.Wrap(0), c, b)) == -1
    expect H.sort(a=H.Divide(C.Left, H.Wrap(1), c, b)) == -1
    expect H.sort(a=H.Divide(C.Left, H.Concat, c, a)) == -1
    expect H.infer(p=H.Identity(H.Atom("bad", -1))) == D.None
```

Selecting the first separator in place of the second preserves the sort while
changing the hyperconfiguration. The same product proof licenses two
abstractions, depending on which input we discharge. For each corresponding left
rule the argument and functor must occupy the positions determined by that
choice.

```qvr
test "division on the second separator cannot discharge the first" =
    let a = H.Atom("A", 2)
    let b = H.Atom("B", 0)
    let k = H.Wrap(2)
    let c = H.Product(k, a, b)
    let pair = H.ProductR(k, H.Identity(a), H.Identity(b))
    let x = H.Combine(k, H.Vector(a), H.Vector(b))
    let y = H.Combine(H.Wrap(1), H.Vector(a), H.Vector(b))
    let up = H.Divide(C.Right, k, c, b)
    let down = H.Divide(C.Left, k, c, a)
    expect H.check(p=pair, x=x, a=c)
    expect not H.check(p=pair, x=y, a=c)
    expect H.check(p=H.DivisionR(C.Right, k, H.Vector(a), b, pair), x=H.Vector(a), a=up)
    expect H.check(p=H.DivisionR(C.Left, k, H.Vector(b), a, pair), x=H.Vector(b), a=down)
    expect H.infer(p=H.DivisionR(C.Right, H.Wrap(1), H.Vector(a), b, pair)) == D.None
    expect H.check(p=H.ProductL(H.Here, k, a, b, pair), x=H.Vector(c), a=c)
    expect H.check(p=H.DivisionL(H.Here, C.Right, k, c, H.Identity(b), H.Identity(c)), x=H.Combine(k, H.Vector(up), H.Vector(b)), a=c)
    expect H.check(p=H.DivisionL(H.Here, C.Left, k, c, H.Identity(a), H.Identity(c)), x=H.Combine(k, H.Vector(a), H.Vector(down)), a=c)
```

Since the cut formula surrounds a fixed infix, the proof substituted for it must
preserve that infix. A frame selecting the entire antecedent fails to meet this
condition. The remaining cases test the inference rules that relate the empty
configuration and the separator to $I$ and $J$, respectively. See [context
substitution](../hypersequent.qvr.md#context-substitution).

```qvr
test "discontinuous cut leaves fixed infixes in the same positions" =
    let a = H.Atom("A", 1)
    let b = H.Atom("B", 0)
    let k = H.Wrap(1)
    let c = H.Product(k, a, b)
    let body = H.ProductR(k, H.Identity(a), H.Identity(b))
    let frame = H.First(k, H.Here, H.Vector(b))
    let f = H.Divide(C.Right, H.Concat, a, b)
    let input = H.Combine(H.Concat, H.Vector(f), H.Vector(b))
    let arg = H.DivisionL(H.Here, C.Right, H.Concat, a, H.Identity(b), H.Identity(a))
    let cut = H.Cut(frame, arg, body)
    expect H.check(p=cut, x=H.Combine(k, input, H.Vector(b)), a=c)
    expect H.infer(p=H.Cut(H.Here, arg, body)) == D.None
    expect H.check(p=H.UnitR(H.J), x=H.Gap, a=H.J)
    expect H.check(p=H.UnitR(H.I), x=H.Empty, a=H.I)
    expect H.infer(p=H.UnitR(a)) == D.None
    expect H.check(p=H.UnitL(H.Here, H.J, H.UnitR(H.J)), x=H.Vector(H.J), a=H.J)
    expect H.check(p=H.UnitL(H.Here, H.I, H.UnitR(H.I)), x=H.Vector(H.I), a=H.I)
```

Each contrast above is settled by exhaustive search or by replaying a
certificate. The [count screen](count.qvr.md) settles a subset of the negative
cases, those in which a hypothesis is missing or left over, without search.

## References

- Hepple, M. (1994). Discontinuity and the Lambek calculus. In *COLING 1994 Volume 2: The 15th International Conference on Computational Linguistics*. [doi:10.3115/991250.991353](https://doi.org/10.3115/991250.991353)
- Hepple, M. (1995). Mixing modes of linguistic description in categorial grammar. In *Seventh Conference of the European Chapter of the Association for Computational Linguistics*. Association for Computational Linguistics. [doi:10.3115/976973.976992](https://doi.org/10.3115/976973.976992)
- Kuznetsov, S. (2017). Eliminating the unit constant in the Lambek calculus with brackets. *arXiv*. [doi:10.48550/arXiv.1711.06361](https://doi.org/10.48550/arXiv.1711.06361)
- Kuznetsov, S., & Okhotin, A. (2017). Conjunctive categorial grammars. In *Proceedings of the 15th Meeting on the Mathematics of Language* (pp. 140-151). Association for Computational Linguistics. [doi:10.18653/v1/W17-3414](https://doi.org/10.18653/v1/W17-3414)
- Lambek, J. (1958). The mathematics of sentence structure. *The American Mathematical Monthly*, 65(3), 154-170. [doi:10.1080/00029890.1958.11989160](https://doi.org/10.1080/00029890.1958.11989160)
- Morrill, G., & Valentín, O. (2010). On calculus of displacement. In *Proceedings of the 10th International Workshop on Tree Adjoining Grammar and Related Frameworks (TAG+10)* (pp. 45-52). Linguistic Department, Yale University. <https://aclanthology.org/W10-4406/>
