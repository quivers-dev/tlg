# Finding and checking a proof

Removing association from a grammar can invalidate a proof of harmonic
composition. To see whether a particular proof survives, pass its certificate to
`check` under the new [calculus](structure.qvr.md). To ask whether a different
proof reaches the same goal under that calculus, call `prove`.

## Certificates

A proof can close at an initial sequent or by the unit axiom. Otherwise, the
rule and premises recorded in `Apply` or `Split` must agree with a step
available at the current sequent. This is why a subproof valid at one occurrence
may fail at another. See the [cut-free inference rules](rules.qvr.md) and the
[certificate test with a different
goal](examples/conformance.qvr.md#a-certificate-written-by-hand).

```qvr
import std.data as D
import categorial as C
import tlg.structure as T
import tlg.rules as R
open T
open R

#! Passing the root sequent separately from the rule instances in the certificate
#! lets us vary either the goal or the structural permissions when checking a
#! proof.
export family Proof : Type deriving (Eq, Show)
    constructor Close : Proof
    constructor Apply : Step * Proof -> Proof
    constructor Split : Step * Proof * Proof -> Proof

#! Exhausting the contraction budget leaves derivability open.
export family Result : Type deriving (Eq, Show)
    constructor Proved : Proof -> Result
    constructor Refuted : Result
    constructor Incomplete : Result
    constructor Invalid : Result

define replay(calc : Calculus, s : Sequent, proof : Proof) : Bool !{} =
    let choices <- steps(calc, s)
    case proof
        Close =>
            let id_ok <- D.member[Step](Step.eq, Identity, choices)
            let unit_ok <- D.member[Step](Step.eq, UnitR, choices)
            return id_ok || unit_ok
        Apply(step, child) =>
            let ok <- D.member[Step](Step.eq, step, choices)
            case step
                Premise(_, x) if ok =>
                    let valid <- replay(calc, x, child)
                    return valid
                _ =>
                    return false
        Split(step, first, second) =>
            let ok <- D.member[Step](Step.eq, step, choices)
            case step
                Premises(_, x, y) if ok =>
                    let l <- replay(calc, x, first)
                    let r <- replay(calc, y, second)
                    return l && r
                _ =>
                    return false

#! A finite derivation can be checked independently of proof search and its
#! contraction budget.
export define check(calc : Calculus, s : Sequent, proof : Proof) : Bool !{} =
    let start <- canonical(calc, s)
    case start
        D.None =>
            return false
        D.Some(goal) =>
            let ok <- replay(calc, goal, proof)
            return ok
```

## Search

If the same sequent occurs twice along a branch of a finite proof, the subproof
at the second occurrence suffices for the first. Proof search can thus abandon a
branch on which a sequent recurs.

Additive conjunction, for instance, may require the same subproof for both
conjuncts. Each branch thus keeps its own record of the sequents visited.

`Proved` returns the first certificate found. `Refuted` reports that the search
exhausted the alternatives in the cut-free system, while `Incomplete` reports
exhaustion of the contraction budget. An ill-formed goal, an invalid postulate,
or a negative budget yields `Invalid`.

```qvr
# Prune a repeated sequent only along the branch on which it has occurred, since
# a different premise may require the same subproof.
define visit(calc : Calculus, s : Sequent, ancestors : D.List[Sequent], budget : Int) : Result !{} =
    let seen <- D.member[Sequent](Sequent.eq, s, ancestors)
    if seen then
        return Refuted
    else
        let choices <- steps(calc, s)
        let found <- explore(calc, choices, D.Cons(s, ancestors), budget, Refuted)
        return found
where
    define explore(system : Calculus, choices : D.List[Step], path : D.List[Sequent], remaining : Int, otherwise : Result) : Result !{} =
        case choices
            D.Nil =>
                return otherwise
            D.Cons(step, rest) =>
                let result <- attempt(system, step, path, remaining)
                case result
                    Refuted =>
                        let next <- explore(system, rest, path, remaining, otherwise)
                        return next
                    Incomplete =>
                        let next <- explore(system, rest, path, remaining, Incomplete)
                        return next
                    _ =>
                        return result
    define attempt(system : Calculus, step : Step, path : D.List[Sequent], remaining : Int) : Result !{} =
        case step
            Premise(inference, smaller) =>
                let cost <- contraction(inference)
                if remaining < cost then
                    return Incomplete
                else
                    let found <- visit(system, smaller, path, remaining - cost)
                    case found
                        Proved(p) =>
                            return Proved(Apply(step, p))
                        _ =>
                            return found
            Premises(_, x, y) =>
                let left <- visit(system, x, path, remaining)
                case left
                    Proved(p) =>
                        let right <- visit(system, y, path, remaining)
                        case right
                            Proved(q) =>
                                return Proved(Split(step, p, q))
                            _ =>
                                return right
                    _ =>
                        return left
            _ =>
                return Proved(Close)
    define contraction(inference : Inference) : Int !{} =
        case inference
            Structural(Contract(_), _, _) =>
                return 1
            _ =>
                return 0
```

## Contraction

Only backward steps that duplicate a resource count against the limit, which
applies independently to each branch and defaults to zero in `prove`. This limit
leaves the checker free to verify any finite legal certificate.

QVR also bounds the number of steps the evaluator can take. If that bound
interrupts the computation, we cannot draw an inference about the derivability of
the sequent.

```qvr
#! The bound applies to contractions on each branch, independently of the number
#! of logical steps in the proof.
export define search(calc : Calculus, s : Sequent, contractions : Int) : Result !{} =
    let start <- canonical(calc, s)
    case start
        D.Some(goal) if contractions >= 0 =>
            let found <- visit(calc, goal, D.Nil, contractions)
            return found
        _ =>
            return Invalid

export define prove(calc : Calculus, s : Sequent) : Result !{} =
    let found <- search(calc, s, 0)
    return found
```

## Replay at a different goal

```qvr example
expect check(calc=With(WithUnit, NL), s=Entails(Empty, C.One), proof=Close)
expect not check(calc=NL, s=Entails(Empty, C.One), proof=Close)
```
