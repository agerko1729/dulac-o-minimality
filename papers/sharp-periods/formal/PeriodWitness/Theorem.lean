module

public import PeriodWitness.Scale
public import PeriodCounts.Configuration

@[expose] public section

/-!
# Numerical graph bounds for parameter integrals in arbitrary dimension

The bound for the integral and its absolute-convergence locus uses
252 iterations. The uncut universal volume needs 225 iterations.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart Counts Horizontal Packing Volumes

attribute [local irreducible] levelZero

theorem scale_verified : Counts.ScaleBound 119 := by
  intro N n r hn hr D h hp hc ⟨M⟩ ⟨t,ht,W,hW,hw⟩
  let s := upper 100 N
  have h₀ : Height.price N ≤ s := up (show 17 ≤ 100 by decide)
  have h₁ : s ≤ upper 119 N := up (by decide)
  have hP : Integral s (Nil.den D) := (lift_integer hp).mono h₀
  have hC (i j q) : Integral s (Nil.num D i j q) := (lift_integer (hc i j q)).mono h₀
  obtain ⟨W',hd,hcov⟩ := effective_cover (Bridge.den_nonzero D) (Bridge.principal D h)
    M (fun _ hx => hx) (hn.trans h₀) (hr.trans h₀) hP hC ht W hW hw
  have hT : Logic.scale s ≤ upper 119 N :=
    Counts.append (k := 100) (j := 19) (scale_le ((show 512 ≤ 1000 by decide).trans (lower 100 N)))
  have hh := Logic.scale_large s
  refine ⟨t,Logic.scale s,W',hcov,?_,ht.trans h₁,by omega,hT⟩
  exact fun i v => ⟨(hd i v).1.trans h₁,(hd i v).2.trans h₁⟩

attribute [local irreducible] upper

theorem integrals_verified : IntegralBound (upper 252) := scale_integral scale_verified

theorem period_integrals : IntegralBound periodFormat := scale_period scale_verified (by omega)

theorem weighted_verified : WeightedBound (upper 223) := by
  intro N m hm hn
  exact model_weighted (model_bound scale_verified) hm (by unfold labelDegree; positivity)
    (by unfold requestSize; omega)

def Claims : Prop :=
  Primrec (upper 252) ∧ Monotone (upper 252) ∧
    (∀ N, upper 252 N ≤ periodFormat N) ∧ IntegralBound (upper 252) ∧ IntegralBound periodFormat ∧
    WeightedBound (upper 223) ∧
    ∀ N m d l, 0 < m → 0 < d → m+d+l ≤ N →
      Psi (arity m d l+1) (weightedGraph (Set.univ : Set (Arrangement m d l))) (upper 225 N) (upper 225 N)

theorem verified : Claims :=
  ⟨upper_pr _,upper_mono _,fun _ => Counts.budget (by omega),integrals_verified,period_integrals,weighted_verified,
    fun _ _ _ _ hm hd h => model_full (model_bound scale_verified) hm hd h⟩

end SharpPeriods.Witness
