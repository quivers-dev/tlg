# Structures and calculi

The antecedent of a sequent in the associative Lambek calculus is a list of
formulas, and the comma that separates them is silently associative. Once
association is a permission that a grammar may withhold, the antecedent must
record how its formulas are grouped: a binary tree with hypotheses $A$ and $B$
is distinct from a single leaf labeled $A \bullet B$, and both can serve as
antecedents in the nonassociative calculus $\mathbf{NL}$, where a product rule
relates what each entails ([Jäger, 2002, §2.1, Fig. 1](https://aclanthology.org/W02-2221/)).

This module defines the two parameters of every judgment the
[proof checker](proof.qvr.md) makes: (i) a *calculus*, given as the list of
structural and logical permissions added to $\mathbf{NL}$; and (ii) a
*structured sequent*, whose antecedent is a tree with mode-labeled forks and
unary brackets. It then defines the validation that a sequent and a calculus
must pass together before any rule applies.

## Structural permissions

Formulas are the [categories](https://github.com/quivers-dev/categorial/blob/main/categorial.qvr.md)
of the `categorial` package. In a multimodal calculus
([Moortgat, 1996](https://doi.org/10.1007/BF00159344)), each binary mode $m$ has its own product and
divisions, each unary mode has its own pair of modalities, and the plain mode is
written without an index:

$$
A, B ::= p \mid A \slash_m B \mid B \backslash_m A \mid A \bullet_m B \mid \Diamond_m A \mid \Box_m^{\downarrow} A \mid \mathbf{1} \mid A \wedge B \mid A \vee B.
$$

A calculus is $\mathbf{NL}$, which admits only the plain binary mode, or a
calculus extended by one law, written `With(law, calc)`. The laws fall into
three groups.

| Law | Effect |
|---|---|
| `BinaryMode(m)`, `UnaryMode(m)` | declare the connectives of mode $m$ |
| `WithUnit`, `Additives`, `ProductFree` | admit $\mathbf{1}$, admit $\wedge$ and $\vee$, or exclude every product |
| `AllowEmpty` | admit the empty antecedent |
| `Associate(m)`, `Exchange(m)` | rebracket or reorder at forks of mode $m$ |
| `Link(i, j)` | prove a conclusion with a fork of mode $i$ from a premise with that fork in mode $j$ |
| `Postulate(P, Q)` | prove a conclusion matching the pattern $P$ from the premise that instantiates $Q$ |
| `Weaken(d, m)`, `Contract(m)`, `Expand(m)` | discard a sister, duplicate a subtree, or merge two equal sisters |

A `BinaryMode` introduces a family of divisions and a product, while a
`UnaryMode` introduces a pair of adjoints. Specifying association or exchange
for one mode leaves the other modes unaffected, which is what allows a single
grammar to combine a rigid mode for one dependency with a flexible mode for
another. A postulate is stated over patterns, in which `Slot(i)` is a variable
ranging over subtrees, `Fork(m, P, Q)` matches a fork of mode $m$, and
`Mark(m, P)` matches a bracket of mode $m$.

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

Adding association to $\mathbf{NL}$ gives $\mathbf{L}$, in which the bracketing
of an antecedent may vary while its leaf order remains fixed. To permit movement
of an argument without giving up that order in general, enclose the argument in
a unary bracket of mode $k$ and add the two postulates of `marked_exchange`,

$$
\langle \Gamma \rangle^k \circ_m \Delta \ \longleftrightarrow\ \Delta \circ_m \langle \Gamma \rangle^k,
$$

or add only one of them to permit movement in one direction. The [one-way
movement example](examples/conformance.qvr.md#a-local-postulate) illustrates the
difference. A lexical item can thus be made
mobile by assigning it a category of the form
$\Diamond_k \Box_k^{\downarrow} A$: the left rule for $\Diamond_k$ introduces
the bracket, the postulate moves the bracketed constituent, and the left rule
for $\Box_k^{\downarrow}$ removes the bracket at the landing site.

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

Antecedents are generated by the grammar in (1), where $\epsilon$ is the empty
structure, $\circ_m$ a fork of mode $m$, and $\langle\ \rangle^m$ a bracket.

$$
\Gamma, \Delta ::= \epsilon \mid A \mid (\Gamma \circ_m \Delta) \mid \langle \Gamma \rangle^m
\tag{1}
$$

A sequent $\Gamma \vdash A$ is `Entails(x, a)`. The *width* of an antecedent is
its number of hypotheses, counted irrespective of forks and brackets.

The smart constructor `combine` treats the empty structure as an identity for
the plain fork, $\epsilon \circ \Gamma = \Gamma = \Gamma \circ \epsilon$, and
only for it. The constructor `Combine` itself retains an empty daughter until
validation has established that the calculus admits it, and normalization
preserves any bracket around an empty structure, since $\langle \epsilon
\rangle^m$ remains a constituent.

In using `sequence` we choose a right-branching tree for a list of hypotheses.
A different choice can affect derivability in $\mathbf{NL}$, and has no effect
in a calculus with plain association.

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
refer to the occurrence affected by an inference through a *frame*
$\Delta[\ ]$, a tree with one hole, represented as the path from the selected
subtree to the root together with the sibling at each fork. Filling the hole of
$\Delta[\ ]$ with $\Gamma$ gives $\Delta[\Gamma]$, computed by `plug`. The same
frame locates the lexical terms affected by the inference in the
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

A sequent is well formed under a calculus if (i) each connective in it belongs
to a declared mode or an admitted group; (ii) each fork and bracket of the
antecedent bears a declared mode; (iii) the antecedent is empty only if the
calculus admits that; and (iv) each formula has a canonical form, which
requires its feature bundles to be consistent.

An underspecified noun may [unify](https://github.com/quivers-dev/categorial/blob/main/categorial/unification.qvr.md)
with a singular noun, though the two categories remain distinct after
normalization. The identity axiom requires equality of the normalized
categories, both of which must belong to the signature. Thus a sequent with an
ill-formed formula on both sides is still invalid. See the
[identity and agreement examples](examples/conformance.qvr.md#features-and-identity).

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

A law `Postulate(P, Q)` licenses the backward step from a conclusion that
matches $P$ to the premise that instantiates $Q$. It is valid if (i) the two
patterns contain the same variables, each occurring once per pattern; (ii) every
mode in either pattern is declared; and (iii) $|P| \geq |Q|$, where $|\cdot|$
counts the forks and marks of a pattern. Condition (i) makes the postulate
linear: it can permute subtrees and move or remove brackets, but it can neither
copy nor delete a hypothesis. Condition (iii) ensures that a backward step never
enlarges the structure, which keeps this part of the search space finite.

A potential worry is that (iii) excludes postulates of linguistic interest that
introduce a bracket when read from conclusion to premise. While such postulates
can be stated, admitting them would let search generate unboundedly deep
structures, and the [contraction budget](proof.qvr.md#contraction)
shows what bounding such a rule costs in completeness. The restriction applies
to search and checking alike, so a certificate cannot use a postulate that
validation rejects.

Weakening, contraction, and expansion have separate rules, each of which a
grammar can license independently of these linear postulates. A `Link` or a
`Contract` must likewise name declared binary modes. See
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

Both `AllowEmpty` and `WithUnit` allow us to ask what follows from an empty
root, though only `WithUnit` also licenses the formula $\mathbf{1}$.

```qvr example
let a = C.Atom("a")
let s = Entails(Empty, C.Over(a, a))
expect canonical(calc=NL, s=s) == D.None
expect canonical(calc=With(AllowEmpty, NL), s=s) == D.Some(s)
expect canonical(calc=With(AllowEmpty, NL), s=Entails(Empty, C.One)) == D.None
```

The [cut-free rules](rules.qvr.md) are stated over the structures and frames
defined here, and [`tlg.count`](count.qvr.md) classifies the laws by whether
they preserve the multiset of hypotheses.

## References

- Jäger, G. (2002). Residuation, structural rules and context freeness. In *Proceedings of the Sixth International Workshop on Tree Adjoining Grammar and Related Frameworks (TAG+6)* (pp. 151-158). Association for Computational Linguistics. <https://aclanthology.org/W02-2221/>
- Moortgat, M. (1996). Multimodal linguistic inference. *Journal of Logic, Language and Information*, 5(3-4), 349-385. [doi:10.1007/BF00159344](https://doi.org/10.1007/BF00159344)
