module

public import SharpLN.LogNoetherian
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

/-!
# Exact relative one-form integrals

Integrate an exact one-form along a finite real chain of arcs.
The relative correction is evaluated on the formal boundary.
Internal endpoints cancel, and the result is the pairing of
the boundary with the primitive minus the correction.
-/

set_option autoImplicit false

noncomputable section

open Set SharpLN.LN
open scoped unitInterval

namespace SharpPeriods.Relative

variable {h m : ℕ}

abbrev OneForm (h m : ℕ) := RealSpace h → RealSpace h →L[ℝ] RealSpace m

theorem primitive_integral {X : Set (RealSpace h)} {ω : OneForm h m}
    {f : RealSpace h → RealSpace m} (hω : ContinuousOn ω X)
    (hf : ∀ x ∈ X, HasFDerivWithinAt f (ω x) X x)
    {x y : RealSpace h} (γ : Path x y) (hc : ContDiffOn ℝ 1 γ.extend I)
    (hγ : ∀ t, γ t ∈ X) :
    CurveIntegrable ω γ ∧ curveIntegral ω γ = f y - f x := by
  have hi := hω.curveIntegrable_of_contDiffOn hc hγ
  refine ⟨hi, ?_⟩
  have hm : MapsTo γ.extend I X := fun _ _ => hγ _
  have hd (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (f ∘ γ.extend) (curveIntegralFun ω γ t) I t := by
    rw [curveIntegralFun_def]
    exact (hf _ (hm ht)).comp_hasDerivWithinAt t
      ((hc.differentiableOn (by norm_num)) t ht).hasDerivWithinAt hm
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (show ContinuousOn (f ∘ γ.extend) I from fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hi
  rw [curveIntegral_def]
  simpa using he

/-- A finite real chain. Separate arcs permit piecewise smooth
paths and cancellation of internal endpoints. -/
structure OneChain (h : ℕ) where
  count : ℕ
  coeff : Fin count → ℝ
  start : Fin count → RealSpace h
  finish : Fin count → RealSpace h
  arc : ∀ i, Path (start i) (finish i)

def OneChain.regular (C : OneChain h) (X : Set (RealSpace h)) : Prop :=
  ∀ i, ContDiffOn ℝ 1 (C.arc i).extend I ∧ ∀ t, C.arc i t ∈ X

def OneChain.boundary (C : OneChain h) : RealSpace h →₀ ℝ :=
  ∑ i, (Finsupp.single (C.finish i) (C.coeff i) - Finsupp.single (C.start i) (C.coeff i))

def OneChain.integral (C : OneChain h) (ω : OneForm h m) (η : RealSpace h → RealSpace m) :=
  (∑ i, C.coeff i • curveIntegral ω (C.arc i)) - Finsupp.linearCombination ℝ η C.boundary

theorem OneChain.integral_exact (C : OneChain h) {X : Set (RealSpace h)} {ω : OneForm h m}
    {f : RealSpace h → RealSpace m} (η : RealSpace h → RealSpace m) (hω : ContinuousOn ω X)
    (hf : ∀ x ∈ X, HasFDerivWithinAt f (ω x) X x) (hc : C.regular X) :
    (∀ i, CurveIntegrable ω (C.arc i)) ∧
      C.integral ω η = Finsupp.linearCombination ℝ (f-η) C.boundary := by
  have he (i) := primitive_integral hω hf (C.arc i) (hc i).1 (hc i).2
  refine ⟨fun i => (he i).1, ?_⟩
  have hi (i) := (he i).2
  simp only [integral, hi, boundary, map_sum, map_sub, Finsupp.linearCombination_single,
    Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  abel

/-- Equality up to the boundary of a finite chain of continuous
paths in the relative subspace. No differentiability of these
auxiliary paths is required. -/
def Homologous (Z : Set (RealSpace h)) (β β' : RealSpace h →₀ ℝ) : Prop :=
  ∃ C : OneChain h, (∀ i t, C.arc i t ∈ Z) ∧ β = β' + C.boundary

theorem Homologous.refl (Z : Set (RealSpace h)) (β : RealSpace h →₀ ℝ) : Homologous Z β β := by
  let C : OneChain h := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0⟩
  exact ⟨C, fun i => i.elim0, by simp [OneChain.boundary, C]⟩

/-- Pairing with a locally constant zero-form descends through
the equivalence on formal boundaries. -/
theorem Homologous.pair {Z : Set (RealSpace h)} {β β' : RealSpace h →₀ ℝ}
    (hβ : Homologous Z β β') {f : RealSpace h → RealSpace m}
    (hf : IsLocallyConstant (fun x : Z => f x)) :
    Finsupp.linearCombination ℝ f β = Finsupp.linearCombination ℝ f β' := by
  obtain ⟨C, hC, he⟩ := hβ
  have hz (i) : f (C.finish i) = f (C.start i) := by
    let g : I → Z := fun t => ⟨C.arc i t, hC i t⟩
    have hg : Continuous g := (C.arc i).continuous.subtype_mk _
    have hw := (hf.comp_continuous hg).apply_eq_of_preconnectedSpace 1 0
    simpa [g] using hw
  rw [he, map_add]
  simp only [OneChain.boundary, map_sum, map_sub, Finsupp.linearCombination_single, hz,
    sub_self, Finset.sum_const_zero, add_zero]

end SharpPeriods.Relative
