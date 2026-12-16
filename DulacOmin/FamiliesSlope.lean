module

public import Hilbert16.Margins
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-!
# A first-order directional derivative test

On an open domain where the derivative exists, its value on a vector
is determined by the graph alone. The test uses the square of a
Euclidean norm after a linear change of coordinates, hence applies
even when the given norm is not definable.
-/

noncomputable section
open Set Filter Topology Hilbert16
namespace DulacOmin

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

def slopeTest (s : Set (X × Y)) (x v : X) (b : Y) (ε t : ℝ) : Prop :=
  ∃ aw : Y × Y, (x, aw.1) ∈ s ∧ (x + t • v, aw.1 + t • aw.2) ∈ s ∧
    Domain.quad (aw.2 - b) < ε

theorem slopeTest_iff {U : Set X} {f : X → Y} {x : X}
    (ho : IsOpen U) (hx : x ∈ U) (hd : DifferentiableAt ℝ f x) (v : X) (b : Y) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ),
      slopeTest {q | q.1 ∈ U ∧ f q.1 = q.2} x v b ε t) ↔ fderiv ℝ f x v = b := by
  let r := fun t : ℝ => x + t • v
  let w := fun t : ℝ => t⁻¹ • (f (r t) - f x)
  let q := fun y : Y => Domain.quad (y - b)
  have hr : HasDerivAt r v 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x).congr_deriv (one_smul _ _)
  have h₀ : r 0 = x := by simp [r]
  have hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), r t ∈ U :=
    (hr.continuousAt.eventually (ho.eventually_mem (h₀.symm ▸ hx))).filter_mono nhdsWithin_le_nhds
  have hw : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ f x v)) := by
    have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hr h₀.symm
    simpa only [Function.comp_apply, zero_add, h₀] using h.tendsto_slope_zero_right
  have hq : ContinuousAt q (fderiv ℝ f x v) :=
    (Domain.analytic_quad _).continuousAt.comp (continuousAt_id.sub continuousAt_const)
  have hl := hq.tendsto.comp hw
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  constructor
  · intro h
    by_contra hn
    have hpos : 0 < q (fderiv ℝ f x v) := by
      unfold q Domain.quad
      apply sq_pos_of_pos
      exact norm_pos_iff.mpr ((Domain.coords Y).map_ne_zero_iff.mpr (sub_ne_zero.mpr hn))
    obtain ⟨ε, hε, he⟩ :=
      (h.and ((eventually_lt_nhds hpos).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨t, ⟨aw, hx', hr', htest⟩, ht, hbad⟩ :=
      (hε.and (hp.and (hl (Ioi_mem_nhds he)))).exists
    have hval : w t = aw.2 := by
      change t⁻¹ • (f (x + t • v) - f x) = aw.2
      rw [hr'.2, hx'.2, add_sub_cancel_left, inv_smul_smul₀ ht.ne']
    change ε < q (w t) at hbad
    rw [hval] at hbad
    exact hbad.not_gt htest
  intro he
  have hzero : q (fderiv ℝ f x v) = 0 := by simp [q, he, Domain.quad]
  filter_upwards [hp] with ε hε
  filter_upwards [hp, hi, hl (Iio_mem_nhds (hzero.symm ▸ hε))] with t ht hU hval
  refine ⟨(f x, w t), ⟨hx, rfl⟩, ⟨hU, ?_⟩, hval⟩
  change f (r t) = f x + t • w t
  rw [show t • w t = f (r t) - f x from smul_inv_smul₀ ht.ne' _]
  abel

end DulacOmin
