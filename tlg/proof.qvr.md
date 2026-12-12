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
import grammar.derivation as V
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

#! An invocation of Apply has one child and Split has two. The count in
#! WrongArity is the number of children given by the certificate.
export family Rejection : Type deriving (Eq, Show)
    constructor IllFormedRoot : Rejection
    constructor CannotClose : Rejection
    constructor WrongArity : Step * Int -> Rejection
    constructor UnlicensedStep : Step -> Rejection

#! A path starts at the root and gives the zero-based child index at
#! each inference. The sequent is the one at the rejected node.
export family Issue : Type deriving (Eq, Show)
    constructor At : D.List[Int] * Sequent * Rejection -> Issue

#! Each node retains the sequent and the complete inference instance.
export family ProofNode : Type deriving (Eq, Show)
    constructor Justified : Sequent * Step -> ProofNode

family Admission : Type
    constructor Admitted : Step * D.List[Sequent * Proof] -> Admission
    constructor Rejected : Rejection -> Admission

define admit(calc : Calculus, s : Sequent, proof : Proof) : Admission !{} =
    let choices <- steps(calc, s)
    case proof
        Close =>
            let identity <- D.member[Step](Step.eq, Identity, choices)
            if identity then
                return Admitted(Identity, D.Nil)
            else
                let unit_ok <- D.member[Step](Step.eq, UnitR, choices)
                if unit_ok then
                    return Admitted(UnitR, D.Nil)
                else
                    return Rejected(CannotClose)
        Apply(step, child) =>
            case step
                Premise(_, x) =>
                    let ok <- D.member[Step](Step.eq, step, choices)
                    if ok then
                        return Admitted(step, D.Cons((x, child), D.Nil))
                    else
                        return Rejected(UnlicensedStep(step))
                _ =>
                    return Rejected(WrongArity(step, 1))
        Split(step, first, second) =>
            case step
                Premises(_, x, y) =>
                    let ok <- D.member[Step](Step.eq, step, choices)
                    if ok then
                        return Admitted(step, D.Cons((x, first), D.Cons((y, second), D.Nil)))
                    else
                        return Rejected(UnlicensedStep(step))
                _ =>
                    return Rejected(WrongArity(step, 2))

define replay(calc : Calculus, s : Sequent, proof : Proof) : Bool !{} =
    let node <- admit(calc, s, proof)
    case node
        Admitted(_, children) =>
            let ok <- replay_children(calc, children)
            return ok
        Rejected(_) =>
            return false

define replay_children(calc : Calculus, children : D.List[Sequent * Proof]) : Bool !{} =
    case children
        D.Nil =>
            return true
        D.Cons((s, p), rest) =>
            let ok <- replay(calc, s, p)
            if ok then
                let other <- replay_children(calc, rest)
                return other
            else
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

## Inspecting a proof

A certificate identifies the rule at each sequent and which proofs establish
its premises. `inspect` checks these choices using the same local inference
rules as `check` and returns a tree with the sequent and the exact rule at
each node. The children retain the order of the premises, with the argument
proof first in a left division rule.

An identity can close a proof of a lexical hypothesis, a hypothesis introduced
by abstraction, or one obtained by decomposing a formula. The certificate
identifies the hypothesized formula and its context, so the tree leaves use
`Unlocated`. With an independent mapping from hypotheses to word occurrences,
a caller can assign positions using `grammar.derivation.map_locations`. In
particular, two equal formulas can correspond to different occurrences.

If the proof fails, `At(path, sequent, reason)` reports the first rejected
node in a parent-first, left-to-right traversal. An empty path identifies the
root. If the root sequent is ill formed, the diagnostic records it as given.
Other diagnostics use the canonical sequents checked during replay. The
[worked inspection](examples/inspection.qvr.md) traces a rejected premise
from its child indices.

```qvr
define project(calc : Calculus, s : Sequent, proof : Proof, path : D.List[Int]) : D.Result[Issue, V.Tree[ProofNode]] !{} =
    let node <- admit(calc, s, proof)
    case node
        Admitted(step, D.Nil) =>
            return D.Ok(V.Tip(Justified(s, step), V.Unlocated))
        Admitted(step, children) =>
            let result <- project_children(calc, children, path, 0)
            case result
                D.Ok(trees) =>
                    return D.Ok(V.DerivationBranch(Justified(s, step), trees))
                D.Err(issue) =>
                    return D.Err(issue)
        Rejected(reason) =>
            let root_path <- D.reverse[Int](path)
            return D.Err(At(root_path, s, reason))

define project_children(calc : Calculus, children : D.List[Sequent * Proof], path : D.List[Int], index : Int) : D.Result[Issue, D.List[V.Tree[ProofNode]]] !{} =
    case children
        D.Nil =>
            return D.Ok(D.Nil)
        D.Cons((s, p), rest) =>
            let first <- project(calc, s, p, D.Cons(index, path))
            case first
                D.Err(issue) =>
                    return D.Err(issue)
                D.Ok(tree) =>
                    let following <- project_children(calc, rest, path, index + 1)
                    case following
                        D.Ok(trees) =>
                            return D.Ok(D.Cons(tree, trees))
                        D.Err(issue) =>
                            return D.Err(issue)

export define inspect(calc : Calculus, s : Sequent, proof : Proof) : D.Result[Issue, V.Tree[ProofNode]] !{} =
    let start <- canonical(calc, s)
    case start
        D.None =>
            return D.Err(At(D.Nil, s, IllFormedRoot))
        D.Some(goal) =>
            let result <- project(calc, goal, proof, D.Nil)
            return result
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
