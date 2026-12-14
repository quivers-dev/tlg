# Interpreting a checked proof

A derivation in a Lambek calculus does more than certify that a string is
grammatical. Under the
[Curry-Howard correspondence](https://ncatlab.org/nlab/show/propositions+as+types),
each rule of the calculus is an operation on
[lambda terms](https://en.wikipedia.org/wiki/Lambda_calculus), so that a proof
of $A_1, \dots, A_n \vdash C$ determines how the meanings of the $n$ words
combine into a meaning of type $C$
([van Benthem, 1991](https://doi.org/10.1016/S0049-237X(09)X7024-2); [Moortgat, 1997](https://doi.org/10.1016/B978-044481714-3/50005-9)). Two
proofs of the same sequent may determine different terms, which is how a
type-logical grammar derives, for instance, two scope readings from one string.

This module computes that term for a [certificate](proof.qvr.md#certificates).
The direction and mode of a slash constrain which constituent can serve as an
argument, and the syntactic proof has already resolved those constraints. What
remains is bookkeeping: each hypothesis is assigned a term, in left-to-right
order and irrespective of the brackets enclosing it
([Hepple, 1995, §§2, 6](https://doi.org/10.3115/976973.976992)), and each inference transforms the list
of terms as it transforms the antecedent.

## Term assignment

We write $x_1 : A_1, \dots, x_n : A_n \vdash t : C$ for a sequent whose
hypotheses are labeled by variables and whose goal is labeled by a term over
them. The rules for the divisions are abstraction and application:

$$
\frac{\Gamma \circ x : B \vdash t : A}{\Gamma \vdash \lambda x.\thinspace t : A/B}
\qquad
\frac{\Gamma \vdash u : B \qquad \Delta[z : A] \vdash t : C}{\Delta[f : A/B \circ \Gamma] \vdash t[z := f\thinspace u] : C}
$$

and likewise for $\backslash$, since direction constrains the antecedent and
not the term. The products are pairing and projection, with the multiplicative
product splitting the context and the additive conjunction sharing it:

$$
\frac{\Gamma \vdash t : A \qquad \Delta \vdash u : B}{\Gamma \circ \Delta \vdash \langle t, u \rangle : A \bullet B}
\qquad
\frac{\Delta[x : A \circ y : B] \vdash t : C}{\Delta[z : A \bullet B] \vdash t[x := \pi_1 z,\ y := \pi_2 z] : C}
$$

$$
\frac{\Gamma \vdash t : A \qquad \Gamma \vdash u : B}{\Gamma \vdash \langle t, u \rangle : A \wedge B}
\qquad
\frac{\Delta[x : A_i] \vdash t : C}{\Delta[z : A_1 \wedge A_2] \vdash t[x := \pi_i z] : C}
$$

Additive disjunction is interpreted by its
[Church encoding](https://en.wikipedia.org/wiki/Church_encoding), in which a
value of type $A \vee B$ is a function of two case continuations:

$$
\frac{\Gamma \vdash t : A_i}{\Gamma \vdash \lambda k_1. \lambda k_2.\thinspace k_i\thinspace t : A_1 \vee A_2}
\qquad
\frac{\Delta[x : A] \vdash t_1 : C \qquad \Delta[x : B] \vdash t_2 : C}{\Delta[z : A \vee B] \vdash z\thinspace (\lambda x.\thinspace t_1)\thinspace (\lambda x.\thinspace t_2) : C}
$$

The unit axiom is assigned the identity function $\lambda x.\thinspace x$, the left
rule for the unit discards the term of the unit hypothesis, and the modal rules
leave every term unchanged.

The implementation does not name variables. It carries a list of terms, one per
hypothesis, and performs each substitution at once by rewriting the entry at
the affected position. Bound variables are
[de Bruijn indices](https://en.wikipedia.org/wiki/De_Bruijn_index) over
[`std.syntax.lambda`](https://quivers.dev/reference/stdlib/syntax/lambda.qvr/),
so an abstraction shifts the free indices of every term already in the list.

## From a frame to a position

To locate the term assigned to a hypothesis, we count the hypotheses in the left
siblings recorded by the [frame](structure.qvr.md#the-distinguished-occurrence):

$$
\mathrm{offset}([\ ]) = 0, \qquad
\mathrm{offset}(\Delta[[\ ] \circ_m \Gamma]) = \mathrm{offset}(\Delta[\langle [\ ] \rangle^m]) = \mathrm{offset}(\Delta), \qquad
\mathrm{offset}(\Delta[\Gamma \circ_m [\ ]]) = \mathrm{offset}(\Delta) + |\Gamma|,
$$

where $|\Gamma|$ is the [width](structure.qvr.md#antecedents) of $\Gamma$.
Replacing terms at the resulting offset preserves the assignments outside the
distinguished subtree.

```qvr
import std.data as D
import std.syntax.lambda as L
import categorial as C
import tlg.structure as T
import tlg.rules as R
import tlg.postulate as U
import tlg.proof as P
open T
open R

define offset(frame : Frame) : Int !{} =
    case frame
        Here =>
            return 0
        Inside(_, outer) =>
            let n <- offset(outer)
            return n
        First(_, _, outer) =>
            let n <- offset(outer)
            return n
        Second(_, left, outer) =>
            let n <- offset(outer)
            let k <- width(left)
            return n + k

define replace_at(xs : D.List[L.Lambda.Term], start : Int, n : Int, ys : D.List[L.Lambda.Term]) : D.List[L.Lambda.Term] !{} =
    let prefix <- D.take[L.Lambda.Term](start, xs)
    let suffix <- D.drop[L.Lambda.Term](start + n, xs)
    let right <- D.append[L.Lambda.Term](ys, suffix)
    let all <- D.append[L.Lambda.Term](prefix, right)
    return all

define weaken(xs : D.List[L.Lambda.Term]) : D.List[L.Lambda.Term] !{} =
    case xs
        D.Nil =>
            return D.Nil
        D.Cons(t, rest) =>
            let shifted <- L.Lambda.Term.shift(t, 0, 1)
            let more <- weaken(rest)
            return D.Cons(shifted, more)
```

## Structural steps

A structural rule changes which hypotheses there are or the order in which they
occur, and the term list changes with it. The positions computed by the
[postulate matcher](postulate.qvr.md#instantiating-the-premise) determine how a
structural postulate permutes the lexical meanings, and exchange swaps the two
blocks of terms belonging to the sisters. Association and a link between modes
change no position. Weakening drops the terms of the discarded sister.
Contraction copies the terms assigned to a subtree.

Expansion is the one rule whose interpretation can fail on a valid proof. It
identifies two occurrences with the same category, but the corresponding terms
must also agree if the single occurrence in the premise is to stand for both.
The interpreter thus returns `None` when two merged sisters carry different
terms, as the [test of nonlinear
rules](examples/conformance.qvr.md#proof-interpretations-beyond-application)
shows.

```qvr
define permute(order : D.List[Int], xs : D.List[L.Lambda.Term]) : D.Option[D.List[L.Lambda.Term]] !{} =
    case order
        D.Nil =>
            return D.Some(D.Nil)
        D.Cons(i, rest) =>
            let head <- D.nth[L.Lambda.Term](xs, i)
            let tail <- permute(rest, xs)
            case (head, tail)
                (D.Some(x), D.Some(ys)) =>
                    return D.Some(D.Cons(x, ys))
                _ =>
                    return D.None

define reorder(law : Law, k : Int, selected : Structure, xs : D.List[L.Lambda.Term]) : D.Option[D.List[L.Lambda.Term]] !{} =
    let n <- width(selected)
    let from_k <- D.drop[L.Lambda.Term](k, xs)
    let block <- D.take[L.Lambda.Term](n, from_k)
    case (law, selected)
        (Postulate(p, q), _) =>
            let changed <- U.instantiate(p, q, selected)
            case changed
                D.Some((_, order)) =>
                    let terms <- permute(order, block)
                    case terms
                        D.Some(ys) =>
                            let result <- replace_at(xs, k, n, ys)
                            return D.Some(result)
                        D.None =>
                            return D.None
                D.None =>
                    return D.None
        (Contract(_), _) =>
            let twice <- replace_at(xs, k, 0, block)
            return D.Some(twice)
        (Weaken(d, _), Combine(_, a, _)) =>
            let p <- width(a)
            if d == C.Left then
                let kept <- replace_at(xs, k, p, D.Nil)
                return D.Some(kept)
            else
                let kept <- replace_at(xs, k + p, n - p, D.Nil)
                return D.Some(kept)
        (Expand(_), _) =>
            # Interpreting the two copies in the conclusion as one antecedent
            # requires their lexical assignments to agree.
            case selected
                Combine(_, a, _) =>
                    let p <- width(a)
                    let l <- D.take[L.Lambda.Term](p, block)
                    let r <- D.drop[L.Lambda.Term](p, block)
                    let same <- D.List.eq[L.Lambda.Term](L.Lambda.Term.eq, l, r)
                    if same then
                        let merged <- replace_at(xs, k, n, l)
                        return D.Some(merged)
                    else
                        return D.None
                _ =>
                    return D.None
        (Associate(_), _) =>
            return D.Some(xs)
        (Link(_, _), _) =>
            return D.Some(xs)
        (_, Combine(_, a, _)) =>
            let p <- width(a)
            let l <- D.take[L.Lambda.Term](p, block)
            let r <- D.drop[L.Lambda.Term](p, block)
            let swapped <- D.append[L.Lambda.Term](r, l)
            let result <- replace_at(xs, k, n, swapped)
            return D.Some(result)
        _ =>
            return D.None
```

## Logical steps

In eliminating a product we have access to both projections of the pair
interpreting the product, whereas in eliminating an additive meet we select just
one projection. A directional abstraction introduces a new variable, requiring
that we first shift each open term by one de Bruijn index. The new variable is
placed at the right edge of the list for $/$ and at the left edge for
$\backslash$, matching the position of the hypothetical argument in the premise.

```qvr
# The left rule for product yields both projections and the left rule for meet
# selects one.
define project(frame : Frame, side : D.Option[C.Direction], xs : D.List[L.Lambda.Term]) : D.Option[D.List[L.Lambda.Term]] !{} =
    let k <- offset(frame)
    let term <- D.nth[L.Lambda.Term](xs, k)
    case term
        D.Some(t) =>
            let images <- projections(t, side)
            let updated <- replace_at(xs, k, 1, images)
            return D.Some(updated)
        D.None =>
            return D.None

define projections(t : L.Lambda.Term, side : D.Option[C.Direction]) : D.List[L.Lambda.Term] !{} =
    case side
        D.Some(C.Left) =>
            return D.Cons(L.Fst(t), D.Nil)
        D.Some(C.Right) =>
            return D.Cons(L.Snd(t), D.Nil)
        D.None =>
            return D.Cons(L.Fst(t), D.Cons(L.Snd(t), D.Nil))

define transform(inference : Inference, xs : D.List[L.Lambda.Term]) : D.Option[D.List[L.Lambda.Term]] !{} =
    case inference
        DivisionR(d) =>
            let shifted <- weaken(xs)
            let v = L.Lambda.Term.var(0)
            if d == C.Left then
                return D.Some(D.Cons(v, shifted))
            else
                let right <- D.append[L.Lambda.Term](shifted, D.Cons(v, D.Nil))
                return D.Some(right)
        ProductL(frame) =>
            let result <- project(frame, D.None, xs)
            return result
        MeetL(d, frame) =>
            let result <- project(frame, D.Some(d), xs)
            return result
        UnitL(frame) =>
            let k <- offset(frame)
            let result <- replace_at(xs, k, 1, D.Nil)
            return D.Some(result)
        Structural(law, frame, original) =>
            let k <- offset(frame)
            let result <- reorder(law, k, original, xs)
            return result
        _ =>
            return D.Some(xs)

define enclose(inference : Inference, term : L.Lambda.Term) : L.Lambda.Term !{} =
    case inference
        DivisionR(_) =>
            return L.Lam(term)
        JoinR(d) =>
            let body <- L.Lambda.Term.shift(term, 0, 2)
            if d == C.Left then
                return L.Lam(L.Lam(L.App(L.Lambda.Term.var(1), body)))
            else
                return L.Lam(L.Lam(L.App(L.Lambda.Term.var(0), body)))
        _ =>
            return term
```

## Combining subproofs

In application, a single term for the applied functor replaces the terms for the
functor and its argument in the continuation. Product introduction partitions
the terms between the two premises, one for each factor. Meet introduction makes
the same terms available to both premises. The [examples with projections and
the unit](examples/conformance.qvr.md#proof-interpretations-beyond-application)
compare the terms these rules produce.

We encode disjunction using Church injections and two case continuations. In
this interpretation the unit denotes the identity function, and the modal rules
leave the term unchanged.

```qvr
define interpret_proof(p : P.Proof, xs : D.List[L.Lambda.Term]) : D.Option[L.Lambda.Term] !{} =
    case p
        P.Close =>
            case xs
                D.Cons(t, D.Nil) =>
                    return D.Some(t)
                D.Nil =>
                    return D.Some(L.Lam(L.Lambda.Term.var(0)))
                _ =>
                    return D.None
        P.Apply(Premise(op, _), child) =>
            let updated <- transform(op, xs)
            case updated
                D.Some(ys) =>
                    let result <- interpret_proof(child, ys)
                    case result
                        D.Some(t) =>
                            let term <- enclose(op, t)
                            return D.Some(term)
                        D.None =>
                            return D.None
                D.None =>
                    return D.None
        P.Split(Premises(op, Entails(left, _), _), first, second) =>
            let n <- width(left)
            case op
                DivisionL(d, frame) =>
                    let k <- offset(frame)
                    let result <- apply_at(d, k, n, xs, first, second)
                    return result
                JoinL(frame) =>
                    let k <- offset(frame)
                    let result <- branch_at(k, xs, first, second)
                    return result
                MeetR =>
                    let pair <- pair_of(first, xs, second, xs)
                    return pair
                ProductR =>
                    let l <- D.take[L.Lambda.Term](n, xs)
                    let r <- D.drop[L.Lambda.Term](n, xs)
                    let pair <- pair_of(first, l, second, r)
                    return pair
                _ =>
                    return D.None
        _ =>
            return D.None
where
    define pair_of(a : P.Proof, lefts : D.List[L.Lambda.Term], b : P.Proof, rights : D.List[L.Lambda.Term]) : D.Option[L.Lambda.Term] !{} =
        let fst <- interpret_proof(a, lefts)
        let snd <- interpret_proof(b, rights)
        case (fst, snd)
            (D.Some(x), D.Some(y)) =>
                return D.Some(L.Pair(x, y))
            _ =>
                return D.None
    define apply_at(dir : C.Direction, start : Int, size : Int, env : D.List[L.Lambda.Term], arg : P.Proof, body : P.Proof) : D.Option[L.Lambda.Term] !{} =
        let fpos = select(dir == C.Left, start + size, start)
        let apos = select(dir == C.Left, start, start + 1)
        let fun <- D.nth[L.Lambda.Term](env, fpos)
        let suffix <- D.drop[L.Lambda.Term](apos, env)
        let args <- D.take[L.Lambda.Term](size, suffix)
        let argument <- interpret_proof(arg, args)
        case (fun, argument)
            (D.Some(f), D.Some(a)) =>
                let reduced <- replace_at(env, start, size + 1, D.Cons(L.App(f, a), D.Nil))
                let value <- interpret_proof(body, reduced)
                return value
            _ =>
                return D.None
    define branch_at(start : Int, env : D.List[L.Lambda.Term], a : P.Proof, b : P.Proof) : D.Option[L.Lambda.Term] !{} =
        let sum_term <- D.nth[L.Lambda.Term](env, start)
        let shifted <- weaken(env)
        let extended <- replace_at(shifted, start, 1, D.Cons(L.Lambda.Term.var(0), D.Nil))
        let l <- interpret_proof(a, extended)
        let r <- interpret_proof(b, extended)
        case (sum_term, l, r)
            (D.Some(t), D.Some(x), D.Some(y)) =>
                return D.Some(L.App(L.App(t, L.Lam(x)), L.Lam(y)))
            _ =>
                return D.None
```

## Interpreting the root

Given the original sequent, its certificate, and the lexical assignment,
`meaning` checks the [syntactic proof](proof.qvr.md#certificates) and verifies
that each hypothesis has an assigned term. The resulting term of
`std.syntax.lambda` may still contain redexes. The check leaves the semantic
types of lexical constants unspecified, and termination of normalization may
depend on the term.

A potential worry is that an untyped interpretation gives up the guarantee that
makes the correspondence attractive, namely that a well-typed proof term
normalizes. While a typed target would recover that guarantee, it would also
require a map from every category to a semantic type, which is a property of a
particular grammar and not of the calculus. The interpreter thus fixes only the
shape of the term, which is the part that the proof determines.

```qvr
#! A reading requires a well-formed sequent, a valid proof, and one meaning for
#! each hypothesis in left-to-right order.
export define meaning(calc : Calculus, s : Sequent, proof : P.Proof, terms : D.List[L.Lambda.Term]) : D.Option[L.Lambda.Term] !{} =
    let Entails(x, _) = s
    let n <- width(x)
    let k <- D.length[L.Lambda.Term](terms)
    let ok <- P.check(calc, s, proof)
    if ok && n == k then
        let term <- interpret_proof(proof, terms)
        return term
    else
        return D.None
```

The [conformance tests](examples/conformance.qvr.md#from-a-proof-to-a-lambda-term)
read terms off proofs of lifting and composition, and
[`inspect`](proof.qvr.md#inspecting-a-proof) exposes the same proof as a tree of
sequents.

## References

- Hepple, M. (1995). Mixing modes of linguistic description in categorial grammar. In *Seventh Conference of the European Chapter of the Association for Computational Linguistics*. Association for Computational Linguistics. [doi:10.3115/976973.976992](https://doi.org/10.3115/976973.976992)
- Moortgat, M. (1997). Categorial type logics. In *Handbook of logic and language* (pp. 93-177). Elsevier. [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9)
- van Benthem, J. (1991). *Language in action: Categories, lambdas and dynamic logic*. Studies in Logic and the Foundations of Mathematics, Vol. 130. North-Holland. [doi:10.1016/S0049-237X(09)X7024-2](https://doi.org/10.1016/S0049-237X(09)X7024-2)
