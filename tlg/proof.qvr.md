# Finding and checking a proof

Whether a sequent is derivable and whether a given derivation is correct are
different questions with different costs. Deciding derivability in the
associative Lambek calculus is
[NP-complete](https://en.wikipedia.org/wiki/NP-completeness)
([Pentus, 2006](https://doi.org/10.1016/j.tcs.2006.03.018)), and with contraction a backward search need not
terminate at all, whereas checking a finite derivation takes one pass over it.
The two questions also come apart in use. Removing association from a grammar
can invalidate a proof of harmonic composition, and we may want to know either
whether that particular proof survives or whether some other proof reaches the
same goal.

This module separates the two. A *certificate* is a finite proof object that
records the rule instance used at each node. `check` replays a certificate
against a sequent under a [calculus](structure.qvr.md#structural-permissions),
`inspect` returns the replayed derivation as a tree or locates the first
inference that fails, and `prove` and `search` look for a certificate. All four
consult the same enumeration of [cut-free rule instances](rules.qvr.md), so
search cannot return a certificate that checking rejects.

## Certificates

A certificate is a tree of steps:

$$
\pi ::= \mathsf{Close} \mid \mathsf{Apply}(r, \pi) \mid \mathsf{Split}(r, \pi_1, \pi_2).
$$

Let $\mathrm{steps}_{\mathcal{C}}(\sigma)$ be the set of rule instances with
conclusion $\sigma$ in the calculus $\mathcal{C}$. A certificate *proves*
$\sigma$, written $\pi \Vdash_{\mathcal{C}} \sigma$, under the following
conditions.

- $\mathsf{Close} \Vdash_{\mathcal{C}} \sigma$ iff the identity axiom or the unit
  axiom is in $\mathrm{steps}_{\mathcal{C}}(\sigma)$.
- $\mathsf{Apply}(r, \pi) \Vdash_{\mathcal{C}} \sigma$ iff $r$ is a one-premise
  instance in $\mathrm{steps}_{\mathcal{C}}(\sigma)$ with premise $\sigma'$ and
  $\pi \Vdash_{\mathcal{C}} \sigma'$.
- $\mathsf{Split}(r, \pi_1, \pi_2) \Vdash_{\mathcal{C}} \sigma$ iff $r$ is a
  two-premise instance in $\mathrm{steps}_{\mathcal{C}}(\sigma)$ with premises
  $\sigma_1$ and $\sigma_2$, $\pi_1 \Vdash_{\mathcal{C}} \sigma_1$, and
  $\pi_2 \Vdash_{\mathcal{C}} \sigma_2$.

The root sequent is not part of the certificate. Passing it separately lets us
vary either the goal or the structural permissions while holding the proof
fixed, and it is why a subproof valid at one occurrence may fail at another: the
recorded instance must be among those available at the sequent actually reached.
See the [certificate test with a different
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
```

`check` first validates the root with
[`canonical`](structure.qvr.md#checking-a-structural-postulate) and then decides
$\pi \Vdash_{\mathcal{C}} \sigma$ by replaying the certificate from the root.
Its cost is linear in the number of nodes, times the cost of enumerating the
instances at each node, and it does not depend on the contraction budget of the
search.

```qvr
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
rules as `check` and returns a
[derivation tree](https://github.com/quivers-dev/grammar/blob/main/grammar/derivation.qvr.md)
with the sequent and the exact rule at each node. The children retain the order
of the premises, with the argument proof first in a left division rule.

An identity can close a proof of a lexical hypothesis, a hypothesis introduced
by abstraction, or one obtained by decomposing a formula. The certificate
identifies the hypothesized formula and its context but not a word, so the
leaves of the tree use `Unlocated`. With an independent mapping from hypotheses
to word occurrences, a caller can assign positions using
`grammar.derivation.map_locations`. In particular, two equal formulas can
correspond to different occurrences.

If the proof fails, `At(path, sequent, reason)` reports the first rejected node
in a parent-first, left-to-right traversal. An empty path identifies the root.
The four reasons are (i) `IllFormedRoot`, when the root sequent fails
validation, in which case the diagnostic records it as given; (ii)
`CannotClose`, when `Close` is used where neither axiom applies; (iii)
`WrongArity`, when the number of subproofs disagrees with the number of
premises of the recorded step; and (iv) `UnlicensedStep`, when the recorded step
is not an instance available at that sequent. The last three report the
canonical sequent checked during replay. The
[worked inspection](examples/inspection.qvr.md) traces a rejected premise from
its child indices.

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

Search is depth-first and backward from the goal: at each sequent it tries the
instances returned by `steps` in order and returns the first certificate found.
Two observations bound it.

First, if the same sequent occurs twice along a branch of a finite proof, the
subproof at the second occurrence suffices for the first. A sequent that has a
proof thus has one in which no branch repeats a sequent, and search can abandon
a branch on which a sequent recurs. This matters because association and
exchange are reversible, so that without the check a search would rotate a tree
forever. The record of visited sequents is kept per branch, not globally, since
two premises may legitimately need the same subproof: additive conjunction, for
instance, may require it for both conjuncts.

Second, no rule other than contraction increases the total number of
connectives, forks, and brackets in a sequent, and every formula in a premise is
a subformula of one in the conclusion, so the set of sequents reachable without
contraction is finite. For such a calculus the
search terminates, and its answer is a decision.

`Proved` returns the first certificate found. `Refuted` reports that the search
exhausted the alternatives in the cut-free system, while `Incomplete` reports
exhaustion of the contraction budget on some branch with no proof found
elsewhere. An ill-formed goal, an invalid postulate, or a negative budget yields
`Invalid`.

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
applies independently to each branch and defaults to zero in `prove`. With a
budget of $k$, the search is complete for proofs that use at most $k$
contractions on any branch, and `Incomplete` marks exactly the queries on which
a larger budget might change the answer. This limit leaves the checker free to
verify any finite legal certificate, however many contractions it uses.

QVR also bounds the number of steps the evaluator can take. If that bound
interrupts the computation, we cannot draw an inference about the derivability
of the sequent. Since a refutation must exhaust every alternative, the bound
tends to be reached on underivable sequents in calculi with association and
exchange. The [count screen](count.qvr.md#screened-search) refutes many of
these without search.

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

The certificate `Close` proves $\epsilon \vdash \mathbf{1}$ in a calculus with
the unit and proves nothing at that root in $\mathbf{NL}$, where the sequent is
outside the signature.

```qvr example
expect check(calc=With(WithUnit, NL), s=Entails(Empty, C.One), proof=Close)
expect not check(calc=NL, s=Entails(Empty, C.One), proof=Close)
```

A checked proof can be given a [lambda term](semantics.qvr.md) as its meaning.
The [conformance tests](examples/conformance.qvr.md) require every positive
search result to pass `check`, and the
[chart signatures](chart.qvr.md) answer the same questions for a lexicon and a
string.

## References

- Pentus, M. (2006). Lambek calculus is NP-complete. *Theoretical Computer Science*, 357(1-3), 186-201. [doi:10.1016/j.tcs.2006.03.018](https://doi.org/10.1016/j.tcs.2006.03.018)
