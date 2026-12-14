# Count invariance

A [sequent](https://ncatlab.org/nlab/show/sequent+calculus) of the
[Lambek calculus](https://en.wikipedia.org/wiki/Lambek_calculus) uses each
hypothesis once, so a derivation can neither lose an argument that a functor
seeks nor supply one that no functor seeks. [van Benthem
(1991)](https://doi.org/10.1016/S0049-237X(09)X7024-2) turns this observation
into a numerical test: assign each atom an integer *count* in every formula, and
a derivable sequent has the same count on both sides. Since derivability in the
associative calculus $\mathbf{L}$ is
[NP-complete](https://en.wikipedia.org/wiki/NP-completeness)
([Pentus, 2006](https://doi.org/10.1016/j.tcs.2006.03.018)), while the count
takes one traversal of the sequent per atom, the test can refute a query before
[proof search](proof.qvr.md#search) considers a single bracketing.

This module provides (i) the polarity of each atom occurrence and the count
derived from it; (ii) the order of a category; (iii) a verdict on whether a
sequent is balanced under a given [calculus](structure.qvr.md#structural-permissions),
including the conditions under which the question does not arise; and (iv) a
proof search that consults the verdict first.

## Polarity

An occurrence of an atom $p$ in a category is *positive* or *negative* according
to the number of argument positions that enclose it. An atom occurs positively
in itself. A division $A/B$ or $B \backslash A$ preserves the polarity of the
occurrences in its result $A$ and reverses the polarity of those in its argument
$B$. The product $A \bullet B$, the additives $A \wedge B$ and $A \vee B$, and
the unary modalities $\Diamond A$ and $\Box^{\downarrow} A$ preserve polarity
in every component. Writing $\pi_p(A) = (\pi_p^{+}(A), \pi_p^{-}(A))$ for
the numbers of positive and negative occurrences of $p$ in $A$, we have

$$
\pi_p(A/B) = \pi_p(B \backslash A) = \bigl(\pi_p^{+}(A) + \pi_p^{-}(B),\ \pi_p^{-}(A) + \pi_p^{+}(B)\bigr),
$$

$$
\pi_p(A \bullet B) = \pi_p(A \wedge B) = \pi_p(A \vee B) = \pi_p(A) + \pi_p(B), \qquad \pi_p(\Diamond A) = \pi_p(\Box^{\downarrow} A) = \pi_p(A),
$$

with $\pi_p(p) = (1, 0)$ and $\pi_p(q) = \pi_p(\mathbf{1}) = (0, 0)$ for an
atom $q \neq p$. The mode of a connective plays no role. An atom here is an
atomic [category](https://github.com/quivers-dev/categorial/blob/main/categorial.qvr.md),
with or without a feature bundle, and two atoms are the same just in case the
categories are equal.

```qvr
import std.data as D
import categorial as C
import tlg.structure as T
import tlg.proof as P
open T

#! The pair gives the numbers of positive and negative occurrences, in that
#! order.
export define occurrences(p : C.Category, a : C.Category) : Int * Int !{} =
    case a
        C.Atom(_) =>
            return (select(a == p, 1, 0), 0)
        C.Featured(_, _) =>
            return (select(a == p, 1, 0), 0)
        C.One =>
            return (0, 0)
        C.Diamond(_, x) =>
            let inner <- occurrences(p, x)
            return inner
        C.Boxed(_, x) =>
            let inner <- occurrences(p, x)
            return inner
        _ =>
            let parts <- C.binary(a)
            case parts
                D.Some((C.Divide(_, _), x, y)) =>
                    let (i, j) <- occurrences(p, x)
                    let (k, l) <- occurrences(p, y)
                    return (i + l, j + k)
                D.Some((_, x, y)) =>
                    let (i, j) <- occurrences(p, x)
                    let (k, l) <- occurrences(p, y)
                    return (i + k, j + l)
                D.None =>
                    return (0, 0)
```

## The count

The *count* of $p$ in a formula without additives is the difference between its
positive and negative occurrences, $\sharp_p(A) = \pi_p^{+}(A) - \pi_p^{-}(A)$.
Equivalently, it is defined by the clauses in (1).

$$
\begin{aligned}
\sharp_p(p) &= 1, & \sharp_p(q) &= 0 \quad (q \neq p), & \sharp_p(\mathbf{1}) &= 0, \cr
\sharp_p(A/B) &= \sharp_p(A) - \sharp_p(B), & \sharp_p(B \backslash A) &= \sharp_p(A) - \sharp_p(B), & \sharp_p(A \bullet B) &= \sharp_p(A) + \sharp_p(B), \cr
\sharp_p(\Diamond A) &= \sharp_p(A), & \sharp_p(\Box^{\downarrow} A) &= \sharp_p(A). &&
\end{aligned}
\tag{1}
$$

The count of an [antecedent](structure.qvr.md#antecedents) is the sum of the
counts of its hypotheses, whatever the bracketing, the modes of the forks, or
the unary brackets around them, and the empty antecedent has count zero.

The count has no clause for an additive connective, and no single integer can
serve as one. From
$A$ alone we can derive $A \vee B$, and from $A \wedge B$ we can derive $A$, so
any value assigned to $\sharp_p(A \vee B)$ or $\sharp_p(A \wedge B)$ would have to equal
both $\sharp_p(A)$ and $\sharp_p(B)$. `count` thus returns `None` on a category
with an additive subformula, which `additive` locates. [Valentín, Serret, &
Morrill (2013)](https://doi.org/10.1007/978-3-642-39998-5_17) recover an
invariant for additives by tracking a lower and an upper bound in place of a
single integer. This module implements the integer count only.

```qvr
#! The first additive subformula in left-to-right order, if there is one.
export define additive(a : C.Category) : D.Option[C.Category] !{} =
    case a
        C.Meet(_, _) =>
            return D.Some(a)
        C.Join(_, _) =>
            return D.Some(a)
        C.Diamond(_, x) =>
            let inner <- additive(x)
            return inner
        C.Boxed(_, x) =>
            let inner <- additive(x)
            return inner
        _ =>
            let parts <- C.binary(a)
            case parts
                D.Some((_, x, y)) =>
                    let left <- additive(x)
                    case left
                        D.Some(_) =>
                            return left
                        D.None =>
                            let right <- additive(y)
                            return right
                D.None =>
                    return D.None

#! The count is defined for the multiplicative connectives, the unit, and the
#! unary modalities.
export define count(p : C.Category, a : C.Category) : D.Option[Int] !{} =
    let found <- additive(a)
    case found
        D.Some(_) =>
            return D.None
        D.None =>
            let (i, j) <- occurrences(p, a)
            return D.Some(i - j)
```

## Count invariance

A sequent $\Gamma \vdash A$ is *balanced* if $\sharp_p(\Gamma) = \sharp_p(A)$ for every
atom $p$. Count invariance is the claim in (2).

> (2) If $\Gamma \vdash A$ is derivable and no additive connective occurs in
> it, then $\Gamma \vdash A$ is balanced.

The idea behind (2) is that the count interprets formulas in a model where the
logical rules hold trivially. Take the
[free abelian group](https://en.wikipedia.org/wiki/Free_abelian_group)
$\mathbb{Z}^{P}$ on the set $P$ of atoms, ordered by equality. Addition is
then a product whose two residuals are both subtraction, since
$a + b = c$ iff $a = c - b$ iff $b = c - a$, and so the group is a partially
ordered monoid with [residuals](https://ncatlab.org/nlab/show/residual), though a degenerate one,
in which the product is associative and commutative and has the unit $0$. The
map $A \mapsto (\sharp_p(A) : p \in P)$ interprets each multiplicative connective
by the corresponding operation, and the unary modalities by the identity.

The proof of (2) is an induction on a cut-free derivation built from the
[rules of the package](rules.qvr.md). For the left rule for the rightward
division, the premises give $\sharp_p(\Gamma) = \sharp_p(B)$ and
$\sharp_p(\Delta[A]) = \sharp_p(C)$, and the conclusion follows by (1):

$$
\frac{\Gamma \vdash B \qquad \Delta[A] \vdash C}{\Delta[A/B,\ \Gamma] \vdash C}\ {/}L
\qquad
\sharp_p(\Delta[A/B, \Gamma]) = \sharp_p(\Delta[A]) - \sharp_p(B) + \sharp_p(\Gamma) = \sharp_p(C).
$$

The other logical rules are equally direct. Among the structural laws,
association and exchange rearrange hypotheses, a link changes the mode of a
fork, and a [validated postulate](structure.qvr.md#checking-a-structural-postulate)
mentions each of its variables once on each side. None of these changes the
multiset of hypotheses, and so each preserves the count.

Three laws do change that multiset. Read from conclusion to premise, `Weaken`
discards a hypothesis, `Contract` duplicates a subtree, and `Expand` merges two
equal sisters. Under any of them (2) fails: $a, b \vdash a$ is derivable with
weakening though $\sharp_b$ differs. We refer to these three as *resource laws*,
as descriptive shorthand for the laws of the package that alter the number of
copies of a hypothesis.

A potential worry is that (2) also fails once the calculus declares
`Additives`, since a proof might pass through an additive formula even when its
conclusion contains none. While this would be a concern for a calculus with
cut, the rules that search and the checker share are cut-free, and each premise
they generate consists of subformulas of the conclusion (the
[subformula property](https://ncatlab.org/nlab/show/subformula+property)). A
sequent without additives thus has only additive-free proofs, and (2) applies to
it in any calculus that lacks the three resource laws. This argument does not
extend to proofs supplied from outside with a cut rule, which the
[sequent checker](proof.qvr.md#certificates) does not accept.

## Order

The *order* of a category measures how deeply its arguments are themselves
functors:

$$
o(p) = o(\mathbf{1}) = 0, \qquad o(A/B) = o(B \backslash A) = \max\bigl(o(A),\ o(B) + 1\bigr), \qquad o(A \bullet B) = \max\bigl(o(A),\ o(B)\bigr).
$$

The additives take the maximum of their components, as the product does, and
$o(\Diamond A) = o(\Box^{\downarrow} A) = o(A)$. A first-order category such
as $(np \backslash s)/np$ can be used by application alone. A category of order
two or more, such as the relative pronoun $(n \backslash n)/(s/np)$, has an
argument that the proof must build by hypothetical reasoning, with the
[right rule for division](rules.qvr.md#right-introduction). The order of a
lexicon is thus a rough indication of how much of the calculus beyond the
[application fragment](../tlg.qvr.md#application-and-composition) its
derivations need.

```qvr
#! Unary modalities are transparent, and an atom or the unit has order zero.
export define order(a : C.Category) : Int !{} =
    case a
        C.Diamond(_, x) =>
            let n <- order(x)
            return n
        C.Boxed(_, x) =>
            let n <- order(x)
            return n
        _ =>
            let parts <- C.binary(a)
            case parts
                D.Some((C.Divide(_, _), x, y)) =>
                    let i <- order(x)
                    let j <- order(y)
                    return select(i > j, i, j + 1)
                D.Some((_, x, y)) =>
                    let i <- order(x)
                    let j <- order(y)
                    return select(i > j, i, j)
                D.None =>
                    return 0
```

## The verdict

`balance` first validates the sequent with
[`canonical`](structure.qvr.md#checking-a-structural-postulate), so that an
ill-formed query is reported as such and atoms are compared in their canonical
form. It then asks whether (2) applies. A calculus with a resource law yields
`Inapplicable(ResourceLaw(law))`, naming the outermost such law, and a sequent
with an additive subformula yields `Inapplicable(AdditiveFormula(a))`, naming
the first one in the antecedent or, failing that, in the goal.

```qvr
#! A law that changes the number of copies of a resource, or a formula whose
#! count depends on which of two subformulas a proof selects.
export family Obstacle : Type deriving (Eq, Show)
    constructor ResourceLaw : Law -> Obstacle
    constructor AdditiveFormula : C.Category -> Obstacle

#! Unbalanced records an atom, its count in the antecedent, and its count in the
#! goal, in that order.
export family Verdict : Type deriving (Eq, Show)
    constructor Balanced : Verdict
    constructor Unbalanced : C.Category * Int * Int -> Verdict
    constructor Inapplicable : Obstacle -> Verdict
    constructor IllFormed : Verdict

define resource_law(calc : Calculus) : D.Option[Law] !{} =
    case calc
        NL =>
            return D.None
        With(law, rest) =>
            case law
                Weaken(_, _) =>
                    return D.Some(law)
                Contract(_) =>
                    return D.Some(law)
                Expand(_) =>
                    return D.Some(law)
                _ =>
                    let found <- resource_law(rest)
                    return found

define additive_in(x : Structure) : D.Option[C.Category] !{} =
    case x
        Empty =>
            return D.None
        Hyp(a) =>
            let found <- additive(a)
            return found
        Bracket(_, y) =>
            let found <- additive_in(y)
            return found
        Combine(_, y, z) =>
            let left <- additive_in(y)
            case left
                D.Some(_) =>
                    return left
                D.None =>
                    let right <- additive_in(z)
                    return right
```

When (2) applies, the atoms of the sequent are collected in left-to-right order,
antecedent first, and the count of each is compared across the turnstile.
`Unbalanced(p, i, j)` reports the first atom $p$ for which
$i = \sharp_p(\Gamma)$ and $j = \sharp_p(A)$ differ. A positive difference $i - j$
indicates a surplus of $p$ in the antecedent, as when a noun phrase has no
functor to consume it, and a negative difference indicates an argument position
left unfilled.

```qvr
define atoms(a : C.Category, tail : D.List[C.Category]) : D.List[C.Category] !{} =
    case a
        C.Atom(_) =>
            return D.Cons(a, tail)
        C.Featured(_, _) =>
            return D.Cons(a, tail)
        C.Diamond(_, x) =>
            let inner <- atoms(x, tail)
            return inner
        C.Boxed(_, x) =>
            let inner <- atoms(x, tail)
            return inner
        _ =>
            let parts <- C.binary(a)
            case parts
                D.Some((_, x, y)) =>
                    let right <- atoms(y, tail)
                    let left <- atoms(x, right)
                    return left
                D.None =>
                    return tail

define atoms_in(x : Structure, tail : D.List[C.Category]) : D.List[C.Category] !{} =
    case x
        Empty =>
            return tail
        Hyp(a) =>
            let found <- atoms(a, tail)
            return found
        Bracket(_, y) =>
            let found <- atoms_in(y, tail)
            return found
        Combine(_, y, z) =>
            let right <- atoms_in(z, tail)
            let left <- atoms_in(y, right)
            return left

define weight(p : C.Category, x : Structure) : Int !{} =
    case x
        Empty =>
            return 0
        Hyp(a) =>
            let (i, j) <- occurrences(p, a)
            return i - j
        Bracket(_, y) =>
            let n <- weight(p, y)
            return n
        Combine(_, y, z) =>
            let i <- weight(p, y)
            let j <- weight(p, z)
            return i + j

define compare(names : D.List[C.Category], x : Structure, a : C.Category) : Verdict !{} =
    case names
        D.Nil =>
            return Balanced
        D.Cons(p, rest) =>
            let left <- weight(p, x)
            let (i, j) <- occurrences(p, a)
            if left == i - j then
                let more <- compare(rest, x, a)
                return more
            else
                return Unbalanced(p, left, i - j)

#! Validate the sequent, then report the first atom, in left-to-right order of
#! occurrence, whose counts on the two sides differ.
export define balance(calc : Calculus, s : Sequent) : Verdict !{} =
    let start <- canonical(calc, s)
    let law <- resource_law(calc)
    case (start, law)
        (D.None, _) =>
            return IllFormed
        (D.Some(_), D.Some(l)) =>
            return Inapplicable(ResourceLaw(l))
        (D.Some(Entails(x, a)), D.None) =>
            let left <- additive_in(x)
            let right <- additive(a)
            case (left, right)
                (D.Some(f), _) =>
                    return Inapplicable(AdditiveFormula(f))
                (D.None, D.Some(f)) =>
                    return Inapplicable(AdditiveFormula(f))
                (D.None, D.None) =>
                    let goal_names <- atoms(a, D.Nil)
                    let names <- atoms_in(x, goal_names)
                    let verdict <- compare(names, x, a)
                    return verdict
```

## Screened search

By (2), an `Unbalanced` verdict entails that the exhaustive
[`search`](proof.qvr.md#contraction) of the proof module would return `Refuted`.
The screened search returns that answer directly and otherwise delegates, so the
two functions agree on every query. A negative contraction budget remains
`Invalid`.

The screen removes none of the cost of a balanced query, and balance is far from
sufficient for derivability: every permutation of a derivable antecedent is
balanced. What it adds is a diagnosis. `Refuted` says only that no proof exists,
whereas `Unbalanced` names an atom and the size of the mismatch, which tends to
be what a grammar writer needs when a lexical entry has the wrong number of
arguments.

```qvr
#! Answer Refuted for an unbalanced sequent and search otherwise. The result
#! equals that of the unscreened search with the same budget.
export define search(calc : Calculus, s : Sequent, contractions : Int) : P.Result !{} =
    let verdict <- balance(calc, s)
    case verdict
        Unbalanced(_, _, _) if contractions >= 0 =>
            return P.Refuted
        _ =>
            let found <- P.search(calc, s, contractions)
            return found

export define prove(calc : Calculus, s : Sequent) : P.Result !{} =
    let found <- search(calc, s, 0)
    return found
```

## A missing argument

The application of $a/b$ to $b$ is balanced. Replacing the argument by $a$
leaves two positive occurrences of $a$ in the antecedent against one in the
goal, and the search answers without enumerating a step.

```qvr example
let a = C.Atom("a")
let b = C.Atom("b")
let f = Hyp(C.Over(a, b))
expect balance(calc=NL, s=Entails(Combine(C.Plain, f, Hyp(b)), a)) == Balanced
expect balance(calc=NL, s=Entails(Combine(C.Plain, f, Hyp(a)), a)) == Unbalanced(a, 2, 1)
expect prove(calc=NL, s=Entails(Combine(C.Plain, f, Hyp(a)), a)) == P.Refuted
expect count(p=b, a=C.Over(a, b)) == D.Some(-1)
expect order(a=C.Over(a, C.Under(a, b))) == 2
```

The [worked comparison](examples/count.qvr.md) applies the count to relative
clauses with and without a gap, to word-order variants that it cannot
distinguish, and to the calculi in which it does not apply. The count is defined
here for the categories of the [sequent checker](proof.qvr.md). The formulas of
the [displacement checker](hypersequent.qvr.md), the
[first-order checker](first_order.qvr.md), and the
[Lambek–Grishin chart](grishin.qvr.md) have their own syntax, and a count for
them would need its own clauses.

## References

- Pentus, M. (2006). Lambek calculus is NP-complete. *Theoretical Computer Science*, 357(1-3), 186-201. [doi:10.1016/j.tcs.2006.03.018](https://doi.org/10.1016/j.tcs.2006.03.018)
- Valentín, O., Serret, D., & Morrill, G. (2013). A count invariant for Lambek calculus with additives and bracket modalities. In G. Morrill & M.-J. Nederhof (Eds.), *Formal grammar* (Lecture Notes in Computer Science, pp. 263-276). Springer. [doi:10.1007/978-3-642-39998-5_17](https://doi.org/10.1007/978-3-642-39998-5_17)
- van Benthem, J. (1991). *Language in action: Categories, lambdas and dynamic logic*. Studies in Logic and the Foundations of Mathematics, Vol. 130. North-Holland. [doi:10.1016/S0049-237X(09)X7024-2](https://doi.org/10.1016/S0049-237X(09)X7024-2)
