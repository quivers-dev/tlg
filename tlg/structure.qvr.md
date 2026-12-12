# Structures and calculi

A binary tree with hypotheses A and B is distinct from a single leaf labeled A ·
B. In nonassociative Lambek calculus (NL), both can serve as antecedents, and a
product rule relates their entailments to a given category. See [Jäger 2002,
§2.1, Fig. 1](https://aclanthology.org/W02-2221/).

## Structural permissions

Starting with NL, which admits only the plain binary mode, we can add a law to a
calculus using `With(law, calc)`. A `BinaryMode` introduces a family of divisions
and products, while a `UnaryMode` introduces a pair of adjoints. Specifying
association or exchange for one mode leaves the other modes unaffected.

```qvr
import categorial as C
import std.data as D

#! Each variable in a structural postulate ranges over an entire subtree.
export family Pattern : Type deriving (Eq, Show)
    constructor Slot : Int -> Pattern
    constructor Fork : C.Mode * Pattern * Pattern -> Pattern
    constructor Mark : C.Mode * Pattern -> Pattern

#! A law indexed by mode applies only to the corresponding family of connectives.
export family Law : Type deriving (Eq, Show)
    constructor BinaryMode : C.Mode -> Law
    constructor UnaryMode : C.Mode -> Law
    constructor Associate : C.Mode -> Law
    constructor Exchange : C.Mode -> Law
    constructor Link : C.Mode * C.Mode -> Law
    constructor Postulate : Pattern * Pattern -> Law
    constructor Expand : C.Mode -> Law
    constructor Contract : C.Mode -> Law
    constructor Weaken : C.Direction * C.Mode -> Law
    constructor AllowEmpty : Law
    constructor WithUnit : Law
    constructor ProductFree : Law
    constructor Additives : Law

#! The calculus extends NL by adding each structural or logical permission
#! separately.
export family Calculus : Type deriving (Eq, Show)
    constructor NL : Calculus
    constructor With : Law * Calculus -> Calculus

export define enabled(calc : Calculus, law : Law) : Bool !{} =
    case calc
        NL =>
            let ok <- Law.eq(law, BinaryMode(C.Plain))
            return ok
        With(current, rest) =>
            let same <- Law.eq(current, law)
            if same then
                return true
            else
                let found <- enabled(rest, law)
                return found
```

## Presets

Adding association to NL gives L, in which the bracketing of an antecedent may
vary while its leaf order remains fixed. To permit movement of an argument,
enclose it in a unary bracket and add the postulate in `marked_exchange` for the
desired direction, or add both postulates to permit movement in either
direction. The [one-way movement
example](examples/conformance.qvr.md#a-local-postulate) illustrates the
difference.

```qvr
#! L allows reassociation of a nonempty antecedent.
export define associative() : Calculus !{} =
    return With(Associate(C.Plain), NL)

#! Either sister may exchange places with the other if it bears the designated
#! bracket. The two directions share the same mode declarations.
export define marked_exchange(m : C.Mode, k : C.Mode, calc : Calculus) : Calculus !{} =
    let left = Fork(m, Mark(k, Slot(0)), Slot(1))
    let right = Fork(m, Slot(1), Mark(k, Slot(0)))
    return With(Postulate(left, right), With(Postulate(right, left), calc))

#! Adding the multiplicative unit also licenses the empty antecedent axiom.
export define admits_empty(calc : Calculus) : Bool !{} =
    let allow <- enabled(calc, AllowEmpty)
    let with_unit <- enabled(calc, WithUnit)
    return allow || with_unit
```

## Antecedents

If an empty daughter occurs at a plain fork, concatenation returns the other
daughter. The constructor `Combine` retains the empty daughter until we have
established that the calculus admits it, and normalization preserves any brackets
around it.

In using `sequence` we choose a right-branching tree for a list of hypotheses. A
different choice can affect derivability in NL.

```qvr
export family Structure : Type deriving (Eq, Show)
    constructor Empty : Structure
    constructor Hyp : C.Category -> Structure
    constructor Combine : C.Mode * Structure * Structure -> Structure
    constructor Bracket : C.Mode * Structure -> Structure

export family Sequent : Type deriving (Eq, Show)
    constructor Entails : Structure * C.Category -> Sequent

#! Count each hypothesis once in left-to-right order, irrespective of the
#! brackets enclosing it.
export define width(x : Structure) : Int !{} =
    case x
        Empty =>
            return 0
        Hyp(_) =>
            return 1
        Bracket(_, inner) =>
            let n <- width(inner)
            return n
        Combine(_, l, r) =>
            let p <- width(l)
            let q <- width(r)
            return p + q

#! The empty antecedent acts as an identity only in the plain mode. A bracket
#! enclosing it remains a constituent.
export define combine(m : C.Mode, x : Structure, y : Structure) : Structure !{} =
    case (m, x, y)
        (C.Plain, Empty, _) =>
            return y
        (C.Plain, _, Empty) =>
            return x
        _ =>
            return Combine(m, x, y)

export define comma(x : Structure, y : Structure) : Structure !{} =
    combine(C.Plain, x, y)

#! Right-branch the formulas in their original order.
export define sequence(xs : D.List[C.Category]) : Structure !{} =
    case xs
        D.Nil =>
            return Empty
        D.Cons(a, rest) =>
            let more <- sequence(rest)
            let joined <- comma(Hyp(a), more)
            return joined
```

## The distinguished occurrence

A proof can use two occurrences of the same formula differently. The rules thus
refer to the occurrence affected by an inference through a frame that records
the path from the selected subtree to the root, including the sibling at each
fork. The same frame locates the lexical terms affected by the inference in the
[semantic interpretation](semantics.qvr.md#from-a-frame-to-a-position).

```qvr
#! Filling the hole restores each sibling in its original position and preserves
#! the brackets enclosing the selected subtree.
export family Frame : Type deriving (Eq, Show)
    constructor Here : Frame
    constructor First : C.Mode * Structure * Frame -> Frame
    constructor Second : C.Mode * Structure * Frame -> Frame
    constructor Inside : C.Mode * Frame -> Frame

export define plug(frame : Frame, x : Structure) : Structure !{} =
    case frame
        Here =>
            return x
        First(m, right, rest) =>
            let outer <- combine(m, x, right)
            let result <- plug(rest, outer)
            return result
        Second(m, left, rest) =>
            let outer <- combine(m, left, x)
            let result <- plug(rest, outer)
            return result
        Inside(m, rest) =>
            let outer <- plug(rest, Bracket(m, x))
            return outer
```

## Checking a sequent

An underspecified noun may unify with a singular noun, though the two categories
remain distinct after normalization. The identity axiom requires equality of the
normalized categories, both of which must belong to the signature. Thus a
sequent with an ill-formed formula on both sides is still invalid. See the
[identity and agreement
examples](examples/conformance.qvr.md#features-and-identity).

```qvr
# Check membership in the signature before testing for identity, since even a
# repeated formula may contain a forbidden connective.
define allowed_op(calc : Calculus, op : C.Binary) : Bool !{} =
    case op
        C.Divide(_, m) =>
            let ok <- enabled(calc, BinaryMode(m))
            return ok
        C.Multiply(m) =>
            let ok <- enabled(calc, BinaryMode(m))
            let forbid <- enabled(calc, ProductFree)
            return ok && not forbid
        _ =>
            let ok <- enabled(calc, Additives)
            return ok

define well_formed(calc : Calculus, a : C.Category) : Bool !{} =
    case a
        C.Atom(_) =>
            return true
        C.Featured(_, _) =>
            return true
        C.One =>
            let permitted <- enabled(calc, WithUnit)
            return permitted
        C.Diamond(m, x) =>
            let ok <- unary(calc, m, x)
            return ok
        C.Boxed(m, x) =>
            let ok <- unary(calc, m, x)
            return ok
        _ =>
            let parts <- C.binary(a)
            case parts
                D.Some((op, x, y)) =>
                    let op_ok <- allowed_op(calc, op)
                    let left_ok <- well_formed(calc, x)
                    let right_ok <- well_formed(calc, y)
                    return op_ok && left_ok && right_ok
                D.None =>
                    return false

define unary(calc : Calculus, m : C.Mode, x : C.Category) : Bool !{} =
    let modal <- enabled(calc, UnaryMode(m))
    let inner <- well_formed(calc, x)
    return modal && inner

define formula(calc : Calculus, a : C.Category) : D.Option[C.Category] !{} =
    let ok <- well_formed(calc, a)
    if ok then
        let c <- C.canonical(a)
        return c
    else
        return D.None

define antecedent(calc : Calculus, x : Structure) : D.Option[Structure] !{} =
    case x
        Empty =>
            let admit <- admits_empty(calc)
            if admit then
                return D.Some(Empty)
            else
                return D.None
        Hyp(a) =>
            let checked <- formula(calc, a)
            case checked
                D.Some(b) =>
                    return D.Some(Hyp(b))
                D.None =>
                    return D.None
        Bracket(m, y) =>
            let unary <- enabled(calc, UnaryMode(m))
            let inner <- antecedent(calc, y)
            case inner
                D.Some(a) if unary =>
                    return D.Some(Bracket(m, a))
                _ =>
                    return D.None
        Combine(m, y, z) =>
            let binary <- enabled(calc, BinaryMode(m))
            let left <- antecedent(calc, y)
            let right <- antecedent(calc, z)
            case (left, right)
                (D.Some(a), D.Some(b)) if binary =>
                    let result <- combine(m, a, b)
                    return D.Some(result)
                _ =>
                    return D.None
```

## Checking a structural postulate

For a backward step specified by `Postulate(conclusion, premise)`, the two
patterns must contain the same variables, each occurring once per pattern. The
modes in both patterns must be declared. A backward step can remove brackets and
must preserve or decrease the total number of structural nodes.

Weakening, contraction, and expansion have separate rules, each of which a
grammar can license independently of these linear postulates. See
[instantiation](postulate.qvr.md) for the correspondence between variables and
lexical occurrences.

```qvr
# Read backwards, a postulate can permute resources or remove brackets. Linearity
# and the bound on structural nodes keep this part of the search finite.
define profile(calc : Calculus, p : Pattern) : Bool * Int * D.List[Int] !{} =
    case p
        Slot(i) =>
            return (true, 0, D.Cons(i, D.Nil))
        Mark(m, child) =>
            let ok <- enabled(calc, UnaryMode(m))
            let (valid, n, xs) <- profile(calc, child)
            return (valid && ok, n + 1, xs)
        Fork(m, l, r) =>
            let ok <- enabled(calc, BinaryMode(m))
            let (a, i, xs) <- profile(calc, l)
            let (b, j, ys) <- profile(calc, r)
            let vs <- D.append[Int](xs, ys)
            return (a && b && ok, i + j + 1, vs)

define linear(calc : Calculus, conclusion : Pattern, premise : Pattern) : Bool !{} =
    let (a, i, xs) <- profile(calc, conclusion)
    let (b, j, ys) <- profile(calc, premise)
    let l <- D.sort[Int](D.ord_int, xs)
    let r <- D.sort[Int](D.ord_int, ys)
    let unique <- D.set_from_list[Int](D.ord_int, xs)
    let variables <- D.set_size[Int](unique)
    let occurrences <- D.length[Int](xs)
    let same <- D.List.eq[Int](D.eq_int, l, r)
    return a && b && i >= j && same && variables == occurrences

# A mode introduced by the premise must belong to the declared signature.
define declared_modes(calc : Calculus, laws : Calculus) : Bool !{} =
    case laws
        NL =>
            return true
        With(law, rest) =>
            let more <- declared_modes(calc, rest)
            case law
                Postulate(p, q) =>
                    let ok <- linear(calc, p, q)
                    return ok && more
                Link(i, j) =>
                    let a <- enabled(calc, BinaryMode(i))
                    let b <- enabled(calc, BinaryMode(j))
                    return a && b && more
                Contract(i) =>
                    let ok <- enabled(calc, BinaryMode(i))
                    return ok && more
                _ =>
                    return more

#! Normalize notational variants within the signature, preserving the feature
#! distinctions that determine whether identity applies.
export define canonical(calc : Calculus, s : Sequent) : D.Option[Sequent] !{} =
    let Entails(x, a) = s
    let declared <- declared_modes(calc, calc)
    let left <- antecedent(calc, x)
    let right <- formula(calc, a)
    case (left, right)
        (D.Some(y), D.Some(b)) if declared =>
            return D.Some(Entails(y, b))
        _ =>
            return D.None
```

## An empty proof obligation

Both `AllowEmpty` and `WithUnit` allow us to ask what follows from an empty root,
though only `WithUnit` also licenses the formula `One`.

```qvr example
let a = C.Atom("a")
let s = Entails(Empty, C.Over(a, a))
expect canonical(calc=NL, s=s) == D.None
expect canonical(calc=With(AllowEmpty, NL), s=s) == D.Some(s)
expect canonical(calc=With(AllowEmpty, NL), s=Entails(Empty, C.One)) == D.None
```
