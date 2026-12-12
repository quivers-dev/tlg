# Discontinuity by labeled natural deduction

If a verb combines with its object and then with a modifier, abstracting over
the object leaves a gap between the verb and the modifier. Since ordinary
division introduction discharges a peripheral hypothesis, this derivation
requires a different implication. Hepple distinguishes two such implications
according to whether it is the functor or the argument that contains the gap.
See [Hepple (1994, pp. 1236–1238)](https://aclanthology.org/C94-2201/).

## Four implications

In extraction, the functor surrounds its argument. In infixation, the argument
surrounds its functor. The interpretation of the mode `tlg.gap` as one of these
implications is local to `arrow` and this module. An indexed separator
represents the corresponding position in the [displacement
calculus](hypersequent.qvr.md).

```qvr
import std.data as D
import categorial as C

export family Operator : Type deriving (Eq, Show)
    constructor Prefixation : Operator
    constructor Suffixation : Operator
    constructor Extraction : Operator
    constructor Infixation : Operator

#! The two discontinuous implications share a reserved mode and take the result
#! first, following the convention for ordinary divisions.
export define arrow(op : Operator, result : C.Category, argument : C.Category) : C.Category !{} =
    case op
        Prefixation =>
            return C.Over(result, argument)
        Suffixation =>
            return C.Under(result, argument)
        Extraction =>
            return C.Forward(C.Restricted("tlg.gap"), result, argument)
        Infixation =>
            return C.Backward(C.Restricted("tlg.gap"), result, argument)

define parts(a : C.Category) : D.Option[Operator * C.Category * C.Category] !{} =
    case a
        C.Over(x, y) =>
            return D.Some((Prefixation, x, y))
        C.Under(x, y) =>
            return D.Some((Suffixation, x, y))
        C.Forward(C.Restricted("tlg.gap"), x, y) =>
            return D.Some((Extraction, x, y))
        C.Backward(C.Restricted("tlg.gap"), x, y) =>
            return D.Some((Infixation, x, y))
        _ =>
            return D.None

define admitted(a : C.Category) : Bool !{} =
    case a
        C.Atom(_) =>
            return true
        C.Featured(_, _) =>
            return true
        C.Times(x, y) =>
            let l <- admitted(x)
            let r <- admitted(y)
            return l && r
        _ =>
            let op <- parts(a)
            case op
                D.Some((_, x, y)) =>
                    let l <- admitted(x)
                    let r <- admitted(y)
                    return l && r
                D.None =>
                    return false
```

## The label of a proof

If a word occurs twice, each occurrence must have its own identifier, introduced
by an `Assume` node. In `Use` the first child applies to the second irrespective
of their relative order in the resulting string. The order matters for `Unpack`,
which binds the two components of a product in the order in which they occur. An
`Abstract` node identifies the occurrence to discharge.

```qvr
#! Integers distinguish occurrences of the same word.
export family Derivation : Type deriving (Eq, Show)
    constructor Assume : Int * C.Category -> Derivation
    constructor Use : Derivation * Derivation -> Derivation
    constructor Abstract : Operator * Int * Derivation -> Derivation
    constructor Pair : Derivation * Derivation -> Derivation
    constructor Unpack : Derivation * Int * Int * Derivation -> Derivation

export family Marker : Type deriving (Eq, Show)
    constructor Token : Int * C.Category -> Marker
    constructor Initial : D.List[Marker] -> Marker
    constructor Final : D.List[Marker] -> Marker

export family Reading : Type deriving (Eq, Show)
    constructor Labeled : C.Category * D.List[Marker] -> Reading
```

## Marker equivalence

The markers `Initial(m)` and `Final(m)` identify complementary parts of m
without specifying how many words belong to either part. When the markers become
adjacent in that order, the calculus identifies their concatenation with m (p.
1237, axiom 4). This reduction applies only to markers of the same resource.

```qvr
# Replacing L(m) R(m) by m can expose a further pair of adjacent markers, as can
# discharging an intervening variable.
define reduce(stack : D.List[Marker], rest : D.List[Marker]) : D.List[Marker] !{} =
    case (stack, rest)
        (D.Cons(Initial(x), prev), D.Cons(Final(y), tail)) =>
            let same <- D.List.eq[Marker](Marker.eq, x, y)
            if same then
                let expanded <- D.append[Marker](x, tail)
                let result <- reduce(prev, expanded)
                return result
            else
                let result <- reduce(D.Cons(Final(y), stack), tail)
                return result
        (_, D.Cons(h, t)) =>
            let result <- reduce(D.Cons(h, stack), t)
            return result
        (_, D.Nil) =>
            let result <- D.reverse[Marker](stack)
            return result
```

## Resources and order

A label can mention both halves of a split resource, though the two halves share
an identifier. Taking the intersection of the sets of identifiers thus suffices
to check the disjointness conditions in equations Σ.2–3 and Σ.10–11.

```qvr
# Both halves of a split marker contribute the identifier of the same resource.
define resources(xs : D.List[Marker]) : D.Set[Int] !{} =
    case xs
        D.Nil =>
            return D.SetNil
        D.Cons(h, t) =>
            let rest <- resources(t)
            case h
                Token(k, _) =>
                    let all <- D.set_insert[Int](D.ord_int, k, rest)
                    return all
                Initial(body) =>
                    let more <- resources(body)
                    let all <- D.set_union[Int](D.ord_int, more, rest)
                    return all
                Final(body) =>
                    let more <- resources(body)
                    let all <- D.set_union[Int](D.ord_int, more, rest)
                    return all

define disjoint(xs : D.List[Marker], ys : D.List[Marker]) : Bool !{} =
    let a <- resources(xs)
    let b <- resources(ys)
    let common <- D.set_intersection[Int](D.ord_int, a, b)
    let overlap <- D.set_size[Int](common)
    return overlap == 0

define surround(outside : D.List[Marker], inside : D.List[Marker]) : D.List[Marker] !{} =
    let xs <- D.append[Marker](inside, D.Cons(Final(outside), D.Nil))
    return D.Cons(Initial(outside), xs)

define order(op : Operator, f : D.List[Marker], y : D.List[Marker]) : D.List[Marker] !{} =
    case op
        Prefixation =>
            let xs <- D.append[Marker](f, y)
            return xs
        Suffixation =>
            let xs <- D.append[Marker](y, f)
            return xs
        Extraction =>
            let xs <- surround(f, y)
            return xs
        Infixation =>
            let xs <- surround(y, f)
            return xs
```

## Abstraction

An ordinary division requires the bound occurrence to be peripheral, whereas
extraction allows a whole token to be discharged at any position. In infixation
the parts at opposite edges of the string must form the bound occurrence when
juxtaposed (Σ.8–9). Each abstraction must leave at least one resource free.

```qvr
# Infixation discharges the outside of a split. The other implications discharge
# a whole occurrence, subject to the appropriate edge conditions. Require the
# inside and the combined outside to be nonempty, though either outside piece can
# itself be empty.
define discharge(op : Operator, i : Int, a : C.Category, xs : D.List[Marker]) : D.Option[Reading] !{} =
    let size <- D.length[Marker](xs)
    let result <- try_split(0, 1, size)
    return result
where
    define try_split(start : Int, n : Int, total : Int) : D.Option[Reading] !{} =
        if start >= total || total < 2 then
            return D.None
        else
            if n == total || start + n > total || (op != Infixation && n > 1) then
                let next <- try_split(start + 1, 1, total)
                return next
            else
                let l <- D.take[Marker](start, xs)
                let tail <- D.drop[Marker](start, xs)
                let mid <- D.take[Marker](n, tail)
                let r <- D.drop[Marker](n, tail)
                let outer <- D.append[Marker](l, r)
                let joined <- reduce(D.Nil, outer)
                let (bound, free) <- separate(op, mid, joined)
                let edge = (op != Prefixation || start + n == total) && (op != Suffixation || start == 0)
                case bound
                    D.Cons(Token(j, b), D.Nil) if i == j && edge =>
                        let c <- arrow(op, a, b)
                        return D.Some(Labeled(c, free))
                    _ =>
                        let next <- try_split(start, n + 1, total)
                        return next

define separate(op : Operator, mid : D.List[Marker], outside : D.List[Marker]) : D.List[Marker] * D.List[Marker] !{} =
    if op == Infixation then
        return (outside, mid)
    else
        return (mid, outside)
```

## Application and product elimination

In eliminating a product we replace two adjacent assumptions by the marker
associated with the proof of the product (Σ.7). This requires access to both
assumptions as whole occurrences, ruling out a replacement that would reach
inside one half of an unresolved marker.

```qvr
# The two hypotheses replaced by the product marker must occur next to one
# another in the order of the factors.
define splice(i : Int, a : C.Category, j : Int, b : C.Category, pair : D.List[Marker], xs : D.List[Marker]) : D.Option[D.List[Marker]] !{} =
    case xs
        D.Cons(Token(k, p), D.Cons(Token(l, q), rest)) if k == i && l == j && p == a && q == b =>
            let result <- D.append[Marker](pair, rest)
            return D.Some(result)
        D.Cons(h, t) =>
            let tail <- splice(i, a, j, b, pair, t)
            case tail
                D.Some(ys) =>
                    return D.Some(D.Cons(h, ys))
                D.None =>
                    return D.None
        D.Nil =>
            return D.None

define merge(p : Derivation, x : Reading, y : Reading) : D.Option[Reading] !{} =
    let Labeled(a, f) = x
    let Labeled(b, arg) = y
    let ok <- disjoint(f, arg)
    case p
        Pair(_, _) if ok =>
            let joined <- D.append[Marker](f, arg)
            let xs <- reduce(D.Nil, joined)
            return D.Some(Labeled(C.Times(a, b), xs))
        Unpack(_, i, j, _) if ok =>
            case a
                C.Times(l, r) =>
                    let changed <- splice(i, l, j, r, f, arg)
                    case changed
                        D.Some(joined) =>
                            let xs <- reduce(D.Nil, joined)
                            return D.Some(Labeled(b, xs))
                        _ =>
                            return D.None
                _ =>
                    return D.None
        Use(_, _) if ok =>
            let head <- parts(a)
            case head
                D.Some((op, goal, expected)) if expected == b =>
                    let joined <- order(op, f, arg)
                    let xs <- reduce(D.Nil, joined)
                    return D.Some(Labeled(goal, xs))
                _ =>
                    return D.None
        _ =>
            return D.None
```

## What a reading establishes

A result of the form `Some(Labeled(a, xs))` establishes that the proposed
deduction has type a. We can read off the word order when xs consists entirely
of `Token` values. If some occurrences are still split, resolving their order
requires an account of lexical string terms and of normalization of directional
proof terms, as discussed on p. 1238. The [medial-gap
proof](examples/conformance.qvr.md#a-medial-gap) illustrates when abstraction
gives a label consisting entirely of tokens.

```qvr
#! A labeled natural deduction may establish a type while leaving the internal
#! order of a split resource unresolved.
export define infer(p : Derivation) : D.Option[Reading] !{} =
    case p
        Assume(i, a) =>
            let checked <- C.canonical(a)
            case checked
                D.Some(x) =>
                    let ok <- admitted(x)
                    if ok then
                        return D.Some(Labeled(x, D.Cons(Token(i, x), D.Nil)))
                    else
                        return D.None
                D.None =>
                    return D.None
        Abstract(op, i, body) =>
            let proof <- infer(body)
            case proof
                D.Some(Labeled(a, xs)) =>
                    let lifted <- discharge(op, i, a, xs)
                    return lifted
                D.None =>
                    return D.None
        Use(l, r) =>
            let value <- both(l, r)
            return value
        Pair(l, r) =>
            let value <- both(l, r)
            return value
        Unpack(l, _, _, r) =>
            let value <- both(l, r)
            return value
where
    define both(left : Derivation, right : Derivation) : D.Option[Reading] !{} =
        let lhs <- infer(left)
        let rhs <- infer(right)
        case (lhs, rhs)
            (D.Some(x), D.Some(y)) =>
                let combined <- merge(p, x, y)
                return combined
            _ =>
                return D.None
```

## A resource cannot apply to itself

```qvr example
let a = C.Atom("a")
let b = C.Atom("b")
expect infer(p=Use(Assume(0, C.Over(a, b)), Assume(0, b))) == D.None
```
