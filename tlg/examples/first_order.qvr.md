# Checking a first-order analysis

A proposed analysis in first-order linear logic can go wrong in two unrelated
ways. It can account for the position of every constituent while using one of
its lexical occurrences twice, or it can use each occurrence once while allowing
a witness to escape its scope. A checker that confounded the two would be hard
to trust, since a test that fails for one reason might pass for the other.

We test these conditions independently with the
[MILL1 checker](../first_order.qvr.md). The first four sections vary linearity
and the side conditions on the quantifiers over small formulas. We then apply
the translation of Lambek categories to position formulas, check a proof of a
discontinuous Dutch verb cluster, and derive a sentence from an ordinary lexical
assignment.

## Counting occurrences

Even when the same formula occurs twice, each occurrence constitutes a distinct
hypothesis. From $a, a$ we can prove $a \otimes a$ using each hypothesis once,
but using one hypothesis twice or leaving the other unused invalidates the
proof. We can reverse the order of the two factors in a tensor, since the
tensor of linear logic is commutative, and the same restriction to one use
applies to the hypotheses introduced when we eliminate a tensor.

```qvr
import std.data as D
import categorial as C
import tlg.first_order as M
open M

define one_formula(a : M.Logic.Formula) : D.List[M.Logic.Formula] !{} =
    return D.Cons(a, D.Nil)

define two_formulas(a : M.Logic.Formula, b : M.Logic.Formula) : D.List[M.Logic.Formula] !{} =
    return D.Cons(a, D.Cons(b, D.Nil))

test "tensor introduction and elimination preserve linearity" =
    let a = Pred("a", End)
    let b = Pred("b", End)
    let two = two_formulas(a, a)
    let pair = one_formula(Tensor(a, b))
    expect check(xs=two, p=Pair(Hyp(0), Hyp(1)), goal=Tensor(a, a), parameters=0)
    expect infer(xs=two, p=Pair(Hyp(0), Hyp(0)), parameters=0) == D.None
    expect infer(xs=two, p=Hyp(1), parameters=0) == D.None
    expect check(xs=pair, p=Unpack(Hyp(0), Pair(Hyp(1), Hyp(0))), goal=Tensor(b, a), parameters=0)
    expect infer(xs=pair, p=Unpack(Hyp(0), Hyp(0)), parameters=0) == D.None
```

Even if we can establish the desired conclusion independently of a particular
assumption, implication introduction requires us to discharge one occurrence of
that assumption. There is thus no proof of $b \multimap a$ from $a$, though
there would be in a logic with weakening.

```qvr
test "linear implication abstracts one occurrence" =
    let a = Pred("a", End)
    let b = Pred("b", End)
    let singleton = one_formula(a)
    let identity = Abstract(a, Hyp(0))
    expect check(xs=singleton, p=Apply(identity, Hyp(0)), goal=a, parameters=0)
    expect infer(xs=singleton, p=Abstract(b, Hyp(1)), parameters=0) == D.None
    expect infer(xs=singleton, p=Apply(Abstract(b, Hyp(0)), Hyp(0)), parameters=0) == D.None
    expect infer(xs=D.Nil, p=Abstract(a, Pair(Hyp(0), Hyp(0))), parameters=0) == D.None
```

## Rigidity of a parameter

To check universal introduction, we compare two proposed conclusions that differ
in the index of a parameter already free in a hypothesis. Reading that
hypothesis under the new binder increases the index by one, so that
generalizing over $P(y)$ with $y$ free yields $\forall x.\thinspace P(y)$ and not
$\forall x.\thinspace P(x)$. Substitution under an existential must likewise shift the
free index of the substituted term.

```qvr
test "a quantifier cannot capture an older parameter" =
    let x = M.Logic.Term.var(0)
    let y = M.Logic.Term.var(1)
    let px = Pred("p", Arg(x, End))
    let py = Pred("p", Arg(y, End))
    let xs = one_formula(px)
    let ys = one_formula(All(Exists(span("f", y, x))))
    expect check(xs=xs, p=Generalize(Hyp(0)), goal=All(py), parameters=1)
    expect not check(xs=xs, p=Generalize(Hyp(0)), goal=All(px), parameters=1)
    expect check(xs=ys, p=Specialize(Hyp(0), x), goal=Exists(span("f", y, x)), parameters=1)
    expect not check(xs=ys, p=Specialize(Hyp(0), x), goal=Exists(span("f", x, x)), parameters=1)
    expect infer(xs=xs, p=Hyp(0), parameters=0) == D.None
    expect infer(xs=ys, p=Specialize(Hyp(0), x), parameters=0) == D.None
```

## Existential elimination

The continuation can use the [fresh witness](../first_order.qvr.md#quantifiers)
from existential elimination to introduce another existential or to apply a
universally quantified implication. Identifying the witness with a parameter
from another hypothesis would violate freshness, and allowing it to remain free
in the conclusion would violate its scope, even if another quantifier
intervenes. The last three expectations reject, in turn, a conclusion in which
the witness is free, one in which it is free under a new universal, and an
application to an implication about a different parameter.

```qvr
test "the eigenvariable is fresh and local to the continuation" =
    let x = M.Logic.Term.var(0)
    let a = Pred("p", Arg(x, End))
    let q = Pred("q", End)
    let one = one_formula(Exists(a))
    let every = two_formulas(Exists(a), All(Implies(a, q)))
    let specific = two_formulas(Exists(a), Implies(a, q))
    let use = Open(Hyp(0), Apply(Specialize(Hyp(2), x), Hyp(0)))
    expect check(xs=every, p=use, goal=q, parameters=0)
    expect check(xs=one, p=Open(Hyp(0), Pack(a, x, Hyp(0))), goal=Exists(a), parameters=0)
    expect infer(xs=one, p=Open(Hyp(0), Hyp(0)), parameters=0) == D.None
    expect infer(xs=one, p=Open(Hyp(0), Generalize(Hyp(0))), parameters=0) == D.None
    expect infer(xs=specific, p=Open(Hyp(0), Apply(Hyp(2), Hyp(0))), parameters=1) == D.None
```

## Order of quantification

Consider the two orders of quantification in
[Moot (2013, §2.1, Figs. 1–2)](https://doi.org/10.48550/arXiv.1305.6238). The entailment in (1a) is valid and
its converse (1b) is not.

- (1a) $\exists x.\thinspace \forall y.\thinspace f(x, y) \vdash \forall y.\thinspace \exists x.\thinspace f(x, y)$
- (1b) $\forall y.\thinspace \exists x.\thinspace f(x, y) \nvdash \exists x.\thinspace \forall y.\thinspace f(x, y)$

For (1a), we choose an arbitrary $v$, open the existential at $w$, and
instantiate the universal at $v$, yielding $f(w, v)$. This same $w$ witnesses
$\exists x.\thinspace f(x, v)$. The index of $v$ thus changes from 1 in the continuation
to 2 in the body of the new existential.

For (1b), instantiating the universal at a particular constant would give us a
witness for that constant, but we could not then generalize over the constant.
This rules out the proposed proof. The test shows only that one candidate
certificate is rejected: establishing that no proof exists requires the
argument of Moot's Fig. 1.

```qvr
test "a uniform witness can be used after universal introduction" =
    let x = M.Logic.Term.var(0)
    let y = M.Logic.Term.var(1)
    let z = M.Logic.Term.var(2)
    let fixed = Exists(All(span("f", y, x)))
    let varying = All(Exists(span("f", x, y)))
    let body = Pack(span("f", x, z), x, Specialize(Hyp(0), y))
    let forward = Generalize(Open(Hyp(0), body))
    let tied = All(Exists(span("f", y, x)))
    let reverse = Open(Specialize(Hyp(0), constant("a")), Pack(All(span("f", x, y)), x, Generalize(Hyp(0))))
    expect check(xs=D.Cons(fixed, D.Nil), p=forward, goal=varying, parameters=0)
    expect infer(xs=D.Cons(tied, D.Nil), p=reverse, parameters=0) == D.None
```

## Terms with internal structure

In the hierarchy of [Moot (2013, §6)](https://doi.org/10.48550/arXiv.1305.6238), applying the successor
function increases the level of the term used as the argument of a predicate.
From $\forall x.\thinspace s(x)$, we can specialize at the successor of a fresh
parameter and then generalize over the parameter. For existential introduction,
we hold the predicate fixed and vary the proposed witness, which must match the
premise structurally.

```qvr
test "a complex witness is compared structurally" =
    let x = M.Logic.Term.var(0)
    let sx = Fun("successor", Arg(x, End))
    let s = Pred("s", Arg(x, End))
    let successor = Pred("s", Arg(sx, End))
    let proof = Generalize(Specialize(Hyp(0), sx))
    let xs = one_formula(successor)
    expect check(xs=D.Cons(All(s), D.Nil), p=proof, goal=All(successor), parameters=0)
    expect check(xs=xs, p=Pack(s, sx, Hyp(0)), goal=Exists(s), parameters=1)
    expect infer(xs=xs, p=Pack(s, x, Hyp(0)), parameters=1) == D.None
    expect infer(xs=xs, p=Pack(s, sx, Hyp(0)), parameters=0) == D.None
```

## Translating both slashes and product

The determiner and noun occupy positions 4–5 and 5–6 in the example of
[Moot (2013, §3.2)](https://doi.org/10.48550/arXiv.1305.6238). By the
[translation](../first_order.qvr.md#from-a-lambek-category-to-a-formula), a
determiner $np/n$ spanning 4–5 becomes

$$
\lVert np/n\rVert^{4,5} = \forall x.\ n(5, x) \multimap np(4, x),
$$

so the argument of the rightward slash must start at 5. A following verb takes
the noun phrase as a leftward argument ending at 6. The interior boundary of a
product spanning 4–6 is existentially bound. We also check that the translation
rejects a slash in a mode other than the plain one and an endpoint that is out
of scope.

```qvr
test "Lambek connectives constrain the shared endpoints" =
    let four = constant("4")
    let five = constant("5")
    let six = constant("6")
    let seven = constant("7")
    let x = M.Logic.Term.var(0)
    let np = C.Atom("np")
    let n = C.Atom("n")
    let s = C.Atom("s")
    let det = All(Implies(span("n", five, x), span("np", four, x)))
    let verb = All(Implies(span("np", x, six), span("s", x, seven)))
    let pair = Exists(Tensor(span("n", four, x), span("np", x, six)))
    expect translate(a=C.Over(np, n), l=four, r=five, parameters=0) == D.Some(det)
    expect translate(a=C.Under(s, np), l=six, r=seven, parameters=0) == D.Some(verb)
    expect translate(a=C.Times(n, np), l=four, r=six, parameters=0) == D.Some(pair)
    expect translate(a=C.Forward(C.Restricted("m"), np, n), l=four, r=five, parameters=0) == D.None
    expect translate(a=n, l=x, r=six, parameters=0) == D.None
```

In translating $(np \backslash s)/np$, we introduce the end of the object at
the outer binder and the start of the subject at the inner one:

$$
\lVert (np \backslash s)/np\rVert^{1,2} = \forall y.\ np(2, y) \multimap \forall x.\ \bigl(np(x, 1) \multimap s(x, y)\bigr).
$$

The index for the end of the object must thus increase by one where it occurs
in the result of the inner implication.

```qvr
test "the two arguments of a transitive verb have distinct endpoints" =
    let np = C.Atom("np")
    let transitive = C.Over(C.Under(C.Atom("s"), np), np)
    let x = M.Logic.Term.var(0)
    let y = M.Logic.Term.var(1)
    let l = constant("1")
    let r = constant("2")
    let object_np = span("np", r, x)
    let subject_np = span("np", x, l)
    let result = All(Implies(subject_np, span("s", x, y)))
    expect translate(a=transitive, l=l, r=r, parameters=0) == D.Some(All(Implies(object_np, result)))
```

## A Dutch verb cluster

Dutch embedded clauses place the noun phrase arguments of a series of verbs
before the verbs themselves, with noun phrase $k$ depending on verb $k$. In *Jan Henk Cecilia de nijlpaarden zag helpen voeren* ('Jan saw Henk help
Cecilia feed the hippos'; [Moot, 2013, §3.3 and Appendix C](https://doi.org/10.48550/arXiv.1305.6238)), the
three verbs take four noun phrases as arguments, and the resulting
[cross-serial dependencies](https://en.wikipedia.org/wiki/Cross-serial_dependencies)
are a standard motivation for calculi that go beyond the context-free Lambek
calculus. Each word contributes a separate
hypothesis, including the determiner *de* and the noun *nijlpaarden*. Since the
nominal and verbal parts of an infinitival phrase can be separated, the
predicate `inf` takes two pairs of endpoints.

```qvr
define inf(l : M.Logic.Term, r : M.Logic.Term, i : M.Logic.Term, j : M.Logic.Term) : M.Logic.Formula !{} =
    return Pred("inf", Arg(l, Arg(r, Arg(i, Arg(j, End)))))

define cluster() : D.List[M.Logic.Formula] !{} =
    let a = M.Logic.Term.var(3)
    let b = M.Logic.Term.var(2)
    let c = M.Logic.Term.var(1)
    let d = M.Logic.Term.var(0)
    let six <- constant("6")
    let seven <- constant("7")
    let eight <- constant("8")
    let nine <- constant("9")
    let n1 <- span("np", a, b)
    let n2 <- span("np", b, c)
    let i1 <- inf(c, six, seven, d)
    let final <- span("s", a, d)
    let zag = All(All(All(All(Implies(Tensor(n1, Tensor(n2, i1)), final)))))
    let i2 <- inf(b, c, eight, d)
    let i3 <- inf(a, c, seven, d)
    let helpen = All(All(All(All(Implies(Tensor(n1, i2), i3)))))
    let obj <- span("np", c, d)
    let i4 <- inf(c, d, eight, nine)
    let voeren = All(All(Implies(obj, i4)))
    return D.Cons(zag, D.Cons(helpen, D.Cons(voeren, D.Nil)))

define words() : D.List[M.Logic.Formula] !{} =
    let one <- constant("1")
    let two <- constant("2")
    let three <- constant("3")
    let four <- constant("4")
    let five <- constant("5")
    let six <- constant("6")
    let x = M.Logic.Term.var(0)
    let jan <- span("np", one, two)
    let henk <- span("np", two, three)
    let cecilia <- span("np", three, four)
    let n <- span("n", five, x)
    let np <- span("np", four, x)
    let de = All(Implies(n, np))
    let hippos <- span("n", five, six)
    let verbs <- cluster()
    return D.Cons(jan, D.Cons(henk, D.Cons(cecilia, D.Cons(de, D.Cons(hippos, verbs)))))
```

Combining *voeren* with *de nijlpaarden* yields $\mathit{inf}(4, 6, 8, 9)$: an
infinitive whose nominal part spans 4–6 and whose verbal part spans 8–9.
Combining this result with *helpen* and *Cecilia* yields
$\mathit{inf}(3, 6, 7, 9)$. The highest verb, *zag*, takes that expression
together with *Jan* and *Henk*.

Changing the end of the first segment in the instantiation for *helpen* from 6
to 5 leaves the eight lexical occurrences intact. The proof fails because the
two predicates then disagree about a position in the discontinuous argument.
Compare the way an [indexed displacement
proof](../hypersequent.qvr.md#the-second-separator) distinguishes separator
positions at the same sort.

```qvr
define four_arguments(i : Int, a : M.Logic.Term, b : M.Logic.Term, c : M.Logic.Term, d : M.Logic.Term) : Proof !{} =
    return Specialize(Specialize(Specialize(Specialize(Hyp(i), a), b), c), d)

define analysis(boundary : M.Logic.Term) : Proof !{} =
    let one <- constant("1")
    let two <- constant("2")
    let three <- constant("3")
    let four <- constant("4")
    let six <- constant("6")
    let nine <- constant("9")
    let object_np = Apply(Specialize(Hyp(3), six), Hyp(4))
    let voeren = Specialize(Specialize(Hyp(7), four), six)
    let lowest = Apply(voeren, object_np)
    let helpen <- four_arguments(6, three, four, boundary, nine)
    let middle = Apply(helpen, Pair(Hyp(2), lowest))
    let zag <- four_arguments(5, one, two, three, nine)
    return Apply(zag, Pair(Hyp(0), Pair(Hyp(1), middle)))

test "a discontinuous infinitive must match all four positions" =
    let s = span("s", constant("1"), constant("9"))
    let xs = words()
    expect check(xs=xs, p=analysis(constant("6")), goal=s, parameters=0)
    expect infer(xs=xs, p=analysis(constant("5")), parameters=0) == D.None
```

## From a lexical assignment to a sentence

In *Kim admires Sandy*, the verb occupies $[1, 2)$, so we can instantiate the
two universals at the end of the object (3) and the start of the subject (0),
respectively. Swapping the hypotheses for *Kim* and *Sandy* preserves their
unindexed categories but violates the positional requirements of the verb.

```qvr
test "the position translation distinguishes two occurrences of np" =
    let np = C.Atom("np")
    let s = C.Atom("s")
    let v = C.Over(C.Under(s, np), np)
    let verb = Specialize(Hyp(1), boundary(3))
    let subject = Specialize(Apply(verb, Hyp(2)), boundary(0))
    let swapped = Specialize(Apply(verb, Hyp(0)), boundary(0))
    expect check_sentence(xs=D.Cons(np, D.Cons(v, D.Cons(np, D.Nil))), p=Apply(subject, Hyp(0)), goal=s)
    expect not check_sentence(xs=D.Cons(np, D.Cons(v, D.Cons(np, D.Nil))), p=Apply(swapped, Hyp(2)), goal=s)
    expect not check_sentence(xs=D.Cons(v, D.Cons(np, D.Cons(np, D.Nil))), p=Apply(subject, Hyp(0)), goal=s)
```

Discharging the sole hypothetical $A$ yields a closed proof of $A/A$ from an
empty lexical assignment. This possibility distinguishes the position
translation from $\mathbf{L}$ with its [restriction to nonempty
antecedents](../structure.qvr.md#an-empty-proof-obligation).

```qvr
test "MILL1 admits the empty proof context" =
    let a = C.Atom("a")
    let body = span("a", boundary(0), M.Logic.Term.var(0))
    let id = Generalize(Abstract(body, Hyp(0)))
    expect check_sentence(xs=D.Nil, p=id, goal=C.Over(a, a))
```

The checks in this file accept or reject given certificates, and so they bound
what the checker admits without deciding derivability. The
[conformance tests](conformance.qvr.md) pair each rejected sequent of the
Lambek calculi with an exhaustive [search](../proof.qvr.md#search) instead.

## References

- Moot, R. (2013). Extended Lambek calculi and first-order linear logic. *arXiv*. [doi:10.48550/arXiv.1305.6238](https://doi.org/10.48550/arXiv.1305.6238)
