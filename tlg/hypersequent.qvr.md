# Checking displacement proofs at arbitrary sorts

A constituent of sort n consists of n + 1 segments with n separators.
Concatenation combines two constituents end to end, and wrap inserts one
constituent at the kth separator of another. Each operation gives rise to a
residuated triple. See [Morrill and Valentín (2010, §2, (2)–(4) and Fig.
1)](https://aclanthology.org/W10-4406/).

A certificate can use either triple at any well-formed sort. [The lexical
chart](displacement.qvr.md) restricts application to the case of at most one
separator. A proof can test the choice of separator independently of the sort,
as in the [indexed displacement
examples](examples/conformance.qvr.md#sorted-displacement).

## Sorts and residuals

Consider the two residuals of wrap, X ↑ₖ Y and Y ↓ₖ X. We write the former as
`Divide(C.Right, Wrap(k), X, Y)`. In both cases, given the sorts of X and Y, we
can infer the sort of the missing input, requiring a kth separator only in the
*outer* input. The continuous unit I has sort zero and the discontinuous unit J
has sort one.

```qvr
import categorial as C
import std.data as D

export family Operation : Type deriving (Eq, Show)
    constructor Concat : Operation
    constructor Wrap : Int -> Operation

#! Both residuals take the result first, following the convention in C.Under for
#! the leftward division.
export family Formula : Type deriving (Eq, Show)
    constructor Atom : String * Int -> Formula
    constructor I : Formula
    constructor J : Formula
    constructor Product : Operation * Formula * Formula -> Formula
    constructor Divide : C.Direction * Operation * Formula * Formula -> Formula

#! A missing separator or an ill-sorted subformula yields -1.
export define sort(a : Formula) : Int !{} =
    case a
        Atom(_, n) =>
            return select(n >= 0, n, -1)
        I =>
            return 0
        J =>
            return 1
        Product(op, l, r) =>
            let i <- sort(l)
            let j <- sort(r)
            case op
                Concat if i >= 0 && j >= 0 =>
                    return i + j
                Wrap(k) if k >= 1 && k <= i && j >= 0 =>
                    return i + j - 1
                _ =>
                    return -1
        Divide(d, op, x, y) =>
            let r <- sort(x)
            let b <- sort(y)
            case op
                Concat if b >= 0 && r >= b =>
                    return r - b
                Wrap(k) if b >= 0 && r >= 0 && r + 1 >= b && k >= 1 =>
                    let n = r + 1 - b
                    let outer = select(d == C.Right, n, b)
                    return select(k <= outer, n, -1)
                _ =>
                    return -1
```

## Hyperconfigurations

A vector of sort two has three segments separated by two open positions.
Flattening preserves the category and index of each segment. Thus reassociating a
concatenation leaves the sequence unchanged, while inserting an expression at the
wrong separator changes it. We number the remaining separators from one in order
of occurrence for the next wrap.

```qvr
export family Configuration : Type deriving (Eq, Show)
    constructor Empty : Configuration
    constructor Gap : Configuration
    constructor Vector : Formula -> Configuration
    constructor Combine : Operation * Configuration * Configuration -> Configuration

#! Each segment carries its formula and a zero-based index. At sort two, A/B and
#! A ↑ B each have an initial, a medial, and a final segment.
export family Piece : Type deriving (Eq, Show)
    constructor Segment : Formula * Int -> Piece
    constructor Separator : Piece

define vector(a : Formula) : D.Option[D.List[Piece]] !{} =
    let n <- sort(a)
    if n < 0 then
        return D.None
    else
        let tape <- segments(0, n)
        return D.Some(tape)
where
    define segments(i : Int, last : Int) : D.List[Piece] !{} =
        if i == last then
            return D.Cons(Segment(a, i), D.Nil)
        else
            let rest <- segments(i + 1, last)
            return D.Cons(Segment(a, i), D.Cons(Separator, rest))

define insert(k : Int, xs : D.List[Piece], ys : D.List[Piece]) : D.Option[D.List[Piece]] !{} =
    case xs
        D.Cons(Separator, t) if k == 1 =>
            let joined <- D.append[Piece](ys, t)
            return D.Some(joined)
        D.Cons(h, t) =>
            let next = select(h == Separator, k - 1, k)
            let rest <- insert(next, t, ys)
            case rest
                D.Some(z) =>
                    return D.Some(D.Cons(h, z))
                D.None =>
                    return D.None
        _ =>
            return D.None

define combine(op : Operation, left : D.Option[D.List[Piece]], right : D.Option[D.List[Piece]]) : D.Option[D.List[Piece]] !{} =
    case (left, right)
        (D.Some(x), D.Some(y)) =>
            case op
                Concat =>
                    let merged <- D.append[Piece](x, y)
                    return D.Some(merged)
                Wrap(k) =>
                    let result <- insert(k, x, y)
                    return result
        _ =>
            return D.None

#! Flattening preserves the order of the formula segments and unfilled separators
#! across descriptions of the same hyperconfiguration.
export define flatten(x : Configuration) : D.Option[D.List[Piece]] !{} =
    case x
        Empty =>
            return D.Some(D.Nil)
        Gap =>
            return D.Some(D.Cons(Separator, D.Nil))
        Vector(a) =>
            let result <- vector(a)
            return result
        Combine(op, l, r) =>
            let left <- flatten(l)
            let right <- flatten(r)
            let result <- combine(op, left, right)
            return result
```

## Distinguished hyperoccurrences

To target an occurrence even when its separators are filled, distinguish a
subconfiguration and record what fills its gaps by applying `First(Wrap(k),
...)` to the context for each insertion.

```qvr
#! A distinguished hyperoccurrence can surround any number of fixed infixes.
export family Context : Type deriving (Eq, Show)
    constructor Here : Context
    constructor First : Operation * Context * Configuration -> Context
    constructor Second : Operation * Configuration * Context -> Context

define fill(frame : Context, focus : D.Option[D.List[Piece]]) : D.Option[D.List[Piece]] !{} =
    case frame
        Here =>
            return focus
        First(op, child, other) =>
            let left <- fill(child, focus)
            let right <- flatten(other)
            let result <- combine(op, left, right)
            return result
        Second(op, other, child) =>
            let left <- flatten(other)
            let right <- fill(child, focus)
            let result <- combine(op, left, right)
            return result
```

## Certificates

In introducing a product, `ProductR` combines two premises, whereas in
introducing a division, `DivisionR` specifies the antecedent that remains after
we discharge the argument. For `DivisionL` we give the proof of the argument
first and the continuation second.

In each left rule, filling the specified frame with the distinguished occurrence
must recover the entire antecedent of the continuation. The same restriction
applies to cut.

```qvr
export family Proof : Type deriving (Eq, Show)
    constructor Identity : Formula -> Proof
    constructor UnitR : Formula -> Proof
    constructor UnitL : Context * Formula * Proof -> Proof
    constructor ProductR : Operation * Proof * Proof -> Proof
    constructor ProductL : Context * Operation * Formula * Formula * Proof -> Proof
    constructor DivisionR : C.Direction * Operation * Configuration * Formula * Proof -> Proof
    constructor DivisionL : Context * C.Direction * Operation * Formula * Proof * Proof -> Proof
    constructor Cut : Context * Proof * Proof -> Proof

export family Judgment : Type deriving (Eq, Show)
    constructor Entails : D.List[Piece] * Formula -> Judgment

define unit(a : Formula) : D.Option[D.List[Piece]] !{} =
    case a
        I =>
            return D.Some(D.Nil)
        J =>
            return D.Some(D.Cons(Separator, D.Nil))
        _ =>
            return D.None

define aligned(d : C.Direction, op : Operation, f : D.Option[D.List[Piece]], x : D.Option[D.List[Piece]]) : D.Option[D.List[Piece]] !{} =
    case d
        C.Right =>
            let result <- combine(op, f, x)
            return result
        C.Left =>
            let result <- combine(op, x, f)
            return result

define conclude(tape : D.Option[D.List[Piece]], a : Formula) : D.Option[Judgment] !{} =
    let n <- sort(a)
    case tape
        D.Some(xs) if n >= 0 =>
            return D.Some(Entails(xs, a))
        _ =>
            return D.None
```

## Context substitution

To determine whether a substitution is licit, we first fill the frame with the
original occurrence and compare the resulting sequence with the antecedent of the
premise. Only if the two agree do we fill that same frame with the proposed
replacement. This check can thus detect either an incorrect separator index or a
continuation belonging to a different context.

```qvr
# Substituting for the distinguished hyperoccurrence in a left rule preserves the
# surrounding context, including the material filling its other gaps.
define replace(frame : Context, before : D.Option[D.List[Piece]], after : D.Option[D.List[Piece]], proof : D.Option[Judgment]) : D.Option[Judgment] !{} =
    let old <- fill(frame, before)
    case (old, proof)
        (D.Some(xs), D.Some(Entails(ys, a))) =>
            let same <- D.List.eq[Piece](Piece.eq, xs, ys)
            if same then
                let changed <- fill(frame, after)
                let result <- conclude(changed, a)
                return result
            else
                return D.None
        _ =>
            return D.None
```

## Checking the claimed conclusion

Given a finite certificate, `infer` computes its conclusion, while `check`
compares that conclusion with a specified hyperconfiguration and goal. For a
worked proof using first-order predicates over positions, see the [Dutch verb
cluster](examples/first_order.qvr.md#a-dutch-verb-cluster).

```qvr
#! The conclusion of a finite proof depends on the validity of every premise,
#! including the identification of the distinguished occurrence in its context.
export define infer(p : Proof) : D.Option[Judgment] !{} =
    case p
        Identity(a) =>
            let v <- vector(a)
            let result <- conclude(v, a)
            return result
        UnitR(a) =>
            let v <- unit(a)
            let result <- conclude(v, a)
            return result
        UnitL(frame, a, child) =>
            let base <- unit(a)
            let v <- vector(a)
            let premise <- infer(child)
            let result <- replace(frame, base, v, premise)
            return result
        ProductR(op, l, r) =>
            let left <- infer(l)
            let right <- infer(r)
            case (left, right)
                (D.Some(Entails(xs, a)), D.Some(Entails(ys, b))) =>
                    let combined <- combine(op, D.Some(xs), D.Some(ys))
                    let result <- conclude(combined, Product(op, a, b))
                    return result
                _ =>
                    return D.None
        ProductL(frame, op, a, b, child) =>
            let l <- vector(a)
            let r <- vector(b)
            let before <- combine(op, l, r)
            let after <- vector(Product(op, a, b))
            let premise <- infer(child)
            let result <- replace(frame, before, after, premise)
            return result
        DivisionR(d, op, x, b, child) =>
            let premise <- infer(child)
            let f <- flatten(x)
            let arg <- vector(b)
            let expected <- aligned(d, op, f, arg)
            case (expected, premise)
                (D.Some(xs), D.Some(Entails(ys, a))) =>
                    let same <- D.List.eq[Piece](Piece.eq, xs, ys)
                    if same then
                        let result <- conclude(f, Divide(d, op, a, b))
                        return result
                    else
                        return D.None
                _ =>
                    return D.None
        DivisionL(frame, d, op, a, arg, body) =>
            let first <- infer(arg)
            let second <- infer(body)
            case first
                D.Some(Entails(xs, b)) =>
                    let before <- vector(a)
                    let f <- vector(Divide(d, op, a, b))
                    let after <- aligned(d, op, f, D.Some(xs))
                    let result <- replace(frame, before, after, second)
                    return result
                D.None =>
                    return D.None
        Cut(frame, arg, body) =>
            let first <- infer(arg)
            let second <- infer(body)
            case first
                D.Some(Entails(xs, a)) =>
                    let before <- vector(a)
                    let result <- replace(frame, before, D.Some(xs), second)
                    return result
                D.None =>
                    return D.None

export define check(p : Proof, x : Configuration, a : Formula) : Bool !{} =
    let result <- infer(p)
    let expected <- flatten(x)
    case (result, expected)
        (D.Some(Entails(xs, b)), D.Some(ys)) =>
            let same <- D.List.eq[Piece](Piece.eq, xs, ys)
            return same && a == b
        _ =>
            return false
```

## The second separator

Wrapping a category of sort two around I removes one of its two separators.
Either separator can be selected, but selecting a third yields an ill-formed
formula.

```qvr example
let x = Atom("x", 2)
expect sort(a=Product(Wrap(2), x, I)) == 1
expect sort(a=Product(Wrap(3), x, I)) == -1
expect check(p=UnitR(J), x=Gap, a=J)
```
