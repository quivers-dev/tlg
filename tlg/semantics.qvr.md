# Interpreting a checked proof

The direction and mode of a slash constrain which constituent can serve as the
argument. Once the proof identifies that constituent, its term can be combined
with the functor by lambda application. We assign terms to hypotheses in
left-to-right order, irrespective of the brackets enclosing them. See [Hepple
(1995, §§2, 6)](https://aclanthology.org/E95-1018/).

## From a frame to a position

To locate the term assigned to a hypothesis, count the hypotheses in the left
siblings recorded by the [frame](structure.qvr.md#the-distinguished-occurrence).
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

The positions computed by [the same matcher](postulate.qvr.md) determine how a
structural postulate permutes the lexical meanings. Contraction copies the terms
assigned to a subtree. Expansion can identify two occurrences with the same
category, but the corresponding terms must also agree if the proof is to receive
an interpretation.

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
that we first shift each open term by one de Bruijn index.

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

We encode disjunction using Church injections and two case continuations. In this
interpretation the unit denotes the identity function, and the modal rules leave
the term unchanged.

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
