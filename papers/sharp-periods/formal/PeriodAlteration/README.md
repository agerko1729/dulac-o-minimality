# Local alterations

The qualitative result in §3.5 is available as
`SharpPeriods.Alteration.verified : SharpPeriods.Alteration.Claims`.
The results apply to every nonzero complex polynomial in arbitrary finite
dimension, including dimension zero.

- `bounded_alteration` gives one finite list with compact lifting and a
  finite bound on the order. `CompactLifting.sequences` gives the
  subsequence formulation in the paper.
- Each `Chart` records a nonsingular square polynomial coordinate system
  on an open domain, a polynomial projection, a polynomial unit and
  an exact monomial factorization. The image of every open patch
  meeting the chart has interior. By `Chart.good_iff` the locus
  where all parameters are nonzero is exactly the complement of
  the pulled-back divisor.
- `branch`, `Chart.normal_at` and `Chart.order_line` identify the
  local factors and the exact order seen along a diagonal parameter
  line through any chart point.
- `Projective.atlas` gives finitely many compact sources. Their good
  loci cover the whole principal open, including unbounded subsets,
  through rational maps. `Projective.Window.eqn` is the polynomial
  monomial identity for the divisor including the hyperplane at infinity.
- `compact_cover` also works on a compact set for a function given
  locally by nonsingular implicit polynomial equations, provided its
  germ is nonzero at each point.

The proof follows a convergent ultrafilter through each coordinate
change. It resolves the base coefficients and their weighted
differences, ramifies to clear denominators, and blows up coordinate
pairs. The induction decreases the dimension, the vertical jet order
or the sum of the scaling exponents. A finite-cover argument gives
the compact lists. The projection and unit are then expressed as
polynomial outputs of a common nonsingular implicit system.

## Orders in terms of the input

`order_verified : OrderClaims` additionally proves that the orders admit
a primitive-recursive bound in the dimension and total degree.
`uniform_order` and `Projective.atlas_bound` bound the entire sum of
the exponents. The projective variant marks infinity using one extra
degree. `Bounds.bound_pr` proves primitive recursiveness.

The proof uses one polynomial descent per dimension. Multiplication
on reduced monomials gives an annihilating polynomial for each test
on a tuple of roots. The lowest nonzero coefficient controls every
nonzero implicit branch of that test. The tests include all centered
cluster coefficients and their weighted differences. Their required
degree is bounded in `Probe.descend`. On a resolved base, implicit
factorization at coprime products and division by common monomials
produce all the roots, with multiplicity, after a bounded power
substitution. The same descent bounds the order of every nonzero root
difference. This bounds the depth of the final blowup tree.

## Quantitative chart lists

`cost_verified : CostClaims` combines the affine and projective results
with primitive-recursive bounds in the input dimension and degree.
`effective_lifting` bounds the number of charts in a single global
list. For each compact target, `effective_compact` needs at most that
many compact pieces. `Projective.effective_atlas` covers the entire
principal open. The bounds apply to ambient dimension, monomial order,
total degrees and coefficient one-norms of the implicit equations,
projection and unit. `Projective.Window.map_size` gives the same bound
for the rational map's numerator and denominator.

The main step is `Circuit.lift_estimate`. The coefficients come from
one finite set chosen before any target or branch. Unmarked coordinates
retain their original locations during ramification. Dividing along a
marked coordinate uses a polynomial system for a divided difference.
One implicit reciprocal variable permits normalized coefficients even
for arbitrarily large input constants. Bounded expressions over this
finite set give finitely many polynomial systems. For each system and
exponent vector the chart domain is the interior of the full validity
test. This joins all local patches with identical data.

The charts use complex coefficients and Euclidean open subsets of
affine zero loci. These are existence theorems with primitive-recursive
numerical bounds. They give neither an algorithm producing rational
principal opens nor bounds on reciprocal values on the compact sources.
