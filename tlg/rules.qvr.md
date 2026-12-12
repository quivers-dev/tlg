# Cut-free inference

The same local rules determine which premises the prover considers and which
inferences the checker accepts. A left rule identifies the occurrence to which
it applies. A two-premise rule also records their order, since the [semantic
interpretation](semantics.qvr.md) assigns different roles to the argument proof
and to the continuation in which the result replaces the application.

```qvr
import std.data as D
import categorial as C
import tlg.structure as T
import tlg.postulate as U
open T

#! Recording the distinguished occurrence tells us which of two hypotheses
#! bearing the same formula the rule consumes.
export family Inference : Type deriving (Eq, Show)
    constructor DivisionR : C.Direction -> Inference
    constructor DivisionL : C.Direction * Frame -> Inference
    constructor ProductR : Inference
    constructor ProductL : Frame -> Inference
    constructor DiamondR : Inference
    constructor DiamondL : Frame -> Inference
    constructor BoxR : Inference
    constructor BoxL : Frame -> Inference
    constructor UnitL : Frame -> Inference
    constructor MeetR : Inference
    constructor MeetL : C.Direction * Frame -> Inference
    constructor JoinR : C.Direction -> Inference
    constructor JoinL : Frame -> Inference
    constructor Structural : Law * Frame * Structure -> Inference

export family Step : Type deriving (Eq, Show)
    constructor Identity : Step
    constructor UnitR : Step
    constructor Premise : Inference * Sequent -> Step
    constructor Premises : Inference * Sequent * Sequent -> Step
```

## Principal formulas in the antecedent

To establish Δ[A/B, Γ] ⇒ C by rightward application, we need proofs of both Γ ⇒ B
and Δ[A] ⇒ C ([Lambek (1958,
§8)](https://www.cs.cmu.edu/~fp/courses/15836-f23/misc/Lambek58.pdf)). The first
establishes that Γ can serve as the argument, and the second that A suffices in
the context Δ. For leftward application the argument precedes the functor. In
either case Γ must contain a hypothesis if the calculus excludes empty
antecedents.

```qvr
# A residual can consume its sister. Application to the sister of an ancestor
# first requires a structural step, such as reassociation.
define division_left(d : C.Direction, m : C.Mode, f : Structure, arg : Structure, frame : Frame, goal : C.Category, tail : D.List[Step]) : D.List[Step] !{} =
    case f
        Hyp(a) =>
            let parts <- C.unslash(a)
            case parts
                D.Some((dir, mode, result, expected)) if dir == d && mode == m =>
                    let other <- plug(frame, Hyp(result))
                    return D.Cons(Premises(DivisionL(d, frame), Entails(arg, expected), Entails(other, goal)), tail)
                _ =>
                    return tail
        _ =>
            return tail

# At the selected leaf the principal connective can be a product, a diamond, an
# additive, or the unit.
define leaf(calc : Calculus, a : C.Category, frame : Frame, goal : C.Category, tail : D.List[Step]) : D.List[Step] !{} =
    case a
        C.Diamond(m, b) =>
            let x <- plug(frame, Bracket(m, Hyp(b)))
            return D.Cons(Premise(DiamondL(frame), Entails(x, goal)), tail)
        C.Meet(b, c) =>
            let x <- plug(frame, Hyp(b))
            let y <- plug(frame, Hyp(c))
            return D.Cons(Premise(MeetL(C.Left, frame), Entails(x, goal)), D.Cons(Premise(MeetL(C.Right, frame), Entails(y, goal)), tail))
        C.Join(b, c) =>
            let x <- plug(frame, Hyp(b))
            let y <- plug(frame, Hyp(c))
            return D.Cons(Premises(JoinL(frame), Entails(x, goal), Entails(y, goal)), tail)
        C.One =>
            let x <- plug(frame, Empty)
            return D.Cons(Premise(UnitL(frame), Entails(x, goal)), tail)
        _ =>
            let pair <- C.unproduct(a)
            case pair
                D.Some((m, b, c)) =>
                    let x <- plug(frame, Combine(m, Hyp(b), Hyp(c)))
                    return D.Cons(Premise(ProductL(frame), Entails(x, goal)), tail)
                D.None =>
                    let empty <- admits_empty(calc)
                    if empty then
                        let xs <- division_left(C.Left, C.Plain, Hyp(a), Empty, frame, goal, tail)
                        let ys <- division_left(C.Right, C.Plain, Hyp(a), Empty, frame, goal, xs)
                        return ys
                    else
                        return tail
```

## Structural rules

In a backward step on two identical sisters, expansion replaces them by one
occurrence. Contraction licenses the reverse step and can thus increase the
depth of the search. Weakening discards the sister on the designated side even
if the two differ. The [tests of weakening, expansion, and
contraction](examples/conformance.qvr.md#structural-changes-in-resource-count)
vary these three rules separately. See [Jäger (2002, §4, Fig.
4)](https://aclanthology.org/W02-2221/).

A link between modes also has a direction. Given a conclusion labeled i,
`Link(i,j)` allows us to establish it by proving a premise labeled j ([Hepple
1995, §5, rule 4](https://aclanthology.org/E95-1018/)).

```qvr
# A law specifies which premises we may consider for a given conclusion. In
# particular, Link(i,j) licenses a premise at j for a conclusion at i.
define rewrite(law : Law, x : Structure) : D.List[Structure] !{} =
    case (law, x)
        (Postulate(p, q), _) =>
            let changed <- U.instantiate(p, q, x)
            case changed
                D.Some((y, _)) =>
                    return D.Cons(y, D.Nil)
                D.None =>
                    return D.Nil
        (Associate(m), Combine(n, a, b)) if m == n =>
            let right <- rotate_right(m, a, b)
            case b
                Combine(k, p, q) if k == m =>
                    return D.Cons(Combine(m, Combine(m, a, p), q), right)
                _ =>
                    return right
        (Exchange(m), Combine(n, a, b)) if m == n =>
            return D.Cons(Combine(m, b, a), D.Nil)
        (Link(m, k), Combine(n, a, b)) if m == n =>
            let linked <- combine(k, a, b)
            return D.Cons(linked, D.Nil)
        (Weaken(C.Right, m), Combine(n, a, _)) if m == n =>
            return D.Cons(a, D.Nil)
        (Weaken(C.Left, m), Combine(n, _, b)) if m == n =>
            return D.Cons(b, D.Nil)
        (Expand(m), Combine(n, a, b)) if m == n && a == b =>
            return D.Cons(a, D.Nil)
        (Contract(m), _) if x != Empty =>
            return D.Cons(Combine(m, x, x), D.Nil)
        _ =>
            return D.Nil

define rotate_right(m : C.Mode, a : Structure, b : Structure) : D.List[Structure] !{} =
    case a
        Combine(k, p, q) if k == m =>
            return D.Cons(Combine(m, p, Combine(m, q, b)), D.Nil)
        _ =>
            return D.Nil

define structural(calc : Calculus, x : Structure, frame : Frame, goal : C.Category, tail : D.List[Step]) : D.List[Step] !{} =
    case calc
        NL =>
            return tail
        With(law, rest) =>
            let more <- structural(rest, x, frame, goal, tail)
            let choices <- rewrite(law, x)
            let xs <- insert(law, x, choices, frame, goal, more)
            return xs

define insert(law : Law, original : Structure, choices : D.List[Structure], frame : Frame, goal : C.Category, tail : D.List[Step]) : D.List[Step] !{} =
    case choices
        D.Nil =>
            return tail
        D.Cons(h, t) =>
            let changed <- plug(frame, h)
            let more <- insert(law, original, t, frame, goal, tail)
            return D.Cons(Premise(Structural(law, frame, original), Entails(changed, goal)), more)
```

## Where a left rule can apply

A [frame](structure.qvr.md#the-distinguished-occurrence) records the path to a
selected subtree, including each sibling and bracket encountered along that
path. The box rule requires the matching bracket immediately outside the
hypothesis. Interposing another constituent between them can prevent the rule
from applying.

```qvr
# One traversal identifies the positions at which a left rule can apply.
define focus(calc : Calculus, x : Structure, frame : Frame, goal : C.Category, tail : D.List[Step]) : D.List[Step] !{} =
    let moves <- structural(calc, x, frame, goal, tail)
    case x
        Empty =>
            return moves
        Hyp(a) =>
            let xs <- leaf(calc, a, frame, goal, moves)
            return xs
        Combine(m, a, b) =>
            let ys <- focus(calc, b, Second(m, a, frame), goal, moves)
            let xs <- focus(calc, a, First(m, b, frame), goal, ys)
            let l <- division_left(C.Left, m, b, a, frame, goal, xs)
            let r <- division_left(C.Right, m, a, b, frame, goal, l)
            return r
        Bracket(m, a) =>
            let ys <- focus(calc, a, Inside(m, frame), goal, moves)
            case a
                Hyp(C.Boxed(n, b)) if m == n =>
                    let outside <- plug(frame, Hyp(b))
                    return D.Cons(Premise(BoxL(frame), Entails(outside, goal)), ys)
                _ =>
                    return ys
```

## Right introduction

To introduce a product at a binary root of the appropriate mode, partition the
hypotheses where the tree branches. Reassociation can make another split
available. If the calculus permits empty antecedents, a plain product also
permits a split before the first hypothesis or after the last. These two
possibilities coincide when the tree is empty.

With the additives we keep the tree fixed. We must prove both conjuncts from that
tree to introduce a conjunction, whereas either disjunct suffices to introduce a
disjunction ([Kuznetsov and Okhotin (2017, §5, Fig.
6)](https://aclanthology.org/W17-3414/)).

```qvr
define product_right(calc : Calculus, x : Structure, m : C.Mode, a : C.Category, b : C.Category, tail : D.List[Step]) : D.List[Step] !{} =
    let empty <- admits_empty(calc)
    let xs <- edges(empty && m == C.Plain, x, a, b, tail)
    case x
        Combine(n, p, q) if n == m =>
            return D.Cons(Premises(ProductR, Entails(p, a), Entails(q, b)), xs)
        _ =>
            return xs

define edges(allow : Bool, x : Structure, a : C.Category, b : C.Category, tail : D.List[Step]) : D.List[Step] !{} =
    if allow then
        let l = Premises(ProductR, Entails(Empty, a), Entails(x, b))
        if x == Empty then
            return D.Cons(l, tail)
        else
            let r = Premises(ProductR, Entails(x, a), Entails(Empty, b))
            return D.Cons(l, D.Cons(r, tail))
    else
        return tail

define right_rules(calc : Calculus, x : Structure, goal : C.Category, tail : D.List[Step]) : D.List[Step] !{} =
    case goal
        C.Diamond(m, a) =>
            case x
                Bracket(n, p) if n == m =>
                    return D.Cons(Premise(DiamondR, Entails(p, a)), tail)
                _ =>
                    return tail
        C.Boxed(m, a) =>
            return D.Cons(Premise(BoxR, Entails(Bracket(m, x), a)), tail)
        C.Meet(a, b) =>
            return D.Cons(Premises(MeetR, Entails(x, a), Entails(x, b)), tail)
        C.Join(a, b) =>
            return D.Cons(Premise(JoinR(C.Left), Entails(x, a)), D.Cons(Premise(JoinR(C.Right), Entails(x, b)), tail))
        C.One if x == Empty =>
            return D.Cons(UnitR, tail)
        _ =>
            let pair <- C.unproduct(goal)
            case pair
                D.Some((m, a, b)) =>
                    let xs <- product_right(calc, x, m, a, b, tail)
                    return xs
                D.None =>
                    let slash <- C.unslash(goal)
                    case slash
                        D.Some((d, m, a, b)) =>
                            let p <- extend(d, m, x, Hyp(b))
                            return D.Cons(Premise(DivisionR(d), Entails(p, a)), tail)
                        D.None =>
                            return tail

define extend(d : C.Direction, m : C.Mode, x : Structure, arg : Structure) : Structure !{} =
    case d
        C.Right =>
            let y <- combine(m, x, arg)
            return y
        C.Left =>
            let y <- combine(m, arg, x)
            return y
```

## Enumerating steps

The [public proof operations](proof.qvr.md) validate and normalize the sequent
under the selected calculus before the first recursive call. A direct call to
`steps` presupposes that the sequent is already in this form.

```qvr
#! Enumerate backward steps after checking the formulas and the structure of the
#! antecedent against the calculus.
export define steps(calc : Calculus, s : Sequent) : D.List[Step] !{} =
    let Entails(x, goal) = s
    let uses <- focus(calc, x, Here, goal, D.Nil)
    let introductions <- right_rules(calc, x, goal, uses)
    if x == Hyp(goal) then
        return D.Cons(Identity, introductions)
    else
        return introductions
```
