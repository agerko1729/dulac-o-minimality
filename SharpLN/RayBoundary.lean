module

public import SharpLN.RayCircle
public import SharpLN.RayPerturbation
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

@[expose] public section

/-!
# Regular phase crossings for a fixed radius

Keeping the angle and real target level as one complex coordinate
gives an equidimensional real map onto the affine perturbation
parameters. Its regular values give phase regularity on that cut.
-/

namespace SharpLN.Annular.Ray

open Set Function Filter MeasureTheory
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : V ι → V ι} {U : Set (V ι)}
  (i : ι) (r : ℝ)

private theorem ae_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → E) :
    ∀ᵐ p ∂Measure.addHaar, ∀ q, DifferentiableAt ℝ f q → f q = p → Injective (fderiv ℝ f q) := by
  let S := {q | DifferentiableAt ℝ f q ∧ ¬ Injective (fderiv ℝ f q)}
  have h : Measure.addHaar (f '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero Measure.addHaar
      (fun q hq => hq.1.hasFDerivAt.hasFDerivWithinAt)
      (fun q hq => LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
        (fun h => hq.2 (LinearMap.ker_eq_bot.mp h)))
  apply ae_iff.mpr
  apply measure_mono_null _ h
  intro p hp
  simp only [mem_ofPred_eq, not_forall] at hp
  obtain ⟨q, hd, he, hn⟩ := hp
  exact ⟨q, ⟨hd, hn⟩, he⟩

private def edge (i : ι) (r : ℝ) (F : V ι → V ι) (q : Param ι) : Param ι :=
  (F (circle i r q.1) + lin q.2 (circle i r q.1) - aim i q.1, q.2)

private theorem edge_diff {q : Param ι} (hf : DifferentiableAt ℂ F (circle i r q.1)) :
    DifferentiableAt ℝ (edge i r F) q := by
  have hc : DifferentiableAt ℝ (fun p : Param ι => circle i r p.1) q :=
    (circle_deriv i r q.1).differentiableAt.comp q differentiableAt_fst
  have h := (hf.restrictScalars ℝ).comp q hc
  have hb : DifferentiableAt ℂ (fun p : Param ι => lin p.2 p.1) (circle i r q.1, q.2) := by
    simp only [lin_apply]
    fun_prop
  have hl := (hb.restrictScalars ℝ).comp (f := fun p : Param ι => (circle i r p.1, p.2)) q
    (hc.prodMk differentiableAt_snd)
  exact ((h.fun_add hl).fun_sub ((aim i).differentiableAt.comp q differentiableAt_fst)).prodMk
    differentiableAt_snd

private theorem edge_inj {y : V ι} {M : Mat ι} (hF : DifferentiableAt ℂ F (circle i r y))
    (h : Injective (fderiv ℝ (edge i r F) (y, M))) {w : V ι}
    (hw : (fderiv ℂ F (circle i r y) + lin M) (tangent i r y w) = aim i w) : w = 0 := by
  have hd := (edge_diff i r (q := (y, M)) hF).hasFDerivAt
  have ha := hd.comp (f := fun z => (id z, M)) y
    ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const M y))
  have hf := (hF.hasFDerivAt.fun_add (lin M).hasFDerivAt).restrictScalars ℝ
  have hh := ((hf.comp y (circle_deriv i r y)).fun_sub (aim i).hasFDerivAt).prodMk
    (hasFDerivAt_const M y)
  have he := DFunLike.congr_fun (ha.unique hh) w
  change fderiv ℝ (edge i r F) (y, M) (w, 0) =
    ((fderiv ℂ F (circle i r y) + lin M) (tangent i r y w) - aim i w, 0) at he
  rw [hw, sub_self] at he
  have hz : (w, (0 : Mat ι)) = 0 := h (by rw [he, map_zero]; rfl)
  exact congrArg Prod.fst hz

/-- Phase regularity on the entire cut for almost every perturbation.
The phase multiplier is fixed to one. -/
theorem regular_cut (hf : ∀ x ∈ U, DifferentiableAt ℂ F x) :
    ∀ᵐ p : Param ι ∂Measure.addHaar, ∀ x ∈ trace (shift F p) i U,
      ‖x i‖ = r → x i ≠ 0 → Phase.Regular (shift F p) i 1 x := by
  filter_upwards [ae_regular (edge i r F)] with p hp x hx hr hi
  obtain ⟨y, hy, ha⟩ := circle_surj i r x hr (shift F p x i).re
  have ht : edge i r F (y, p.2) = p := by
    simp only [edge, hy, ha]
    rw [← hx.2, shift, sub_sub_cancel]
  have hF : DifferentiableAt ℂ F (circle i r y) := by rw [hy]; exact hf _ hx.1
  have hd := hp _ (edge_diff i r (q := (y, p.2)) hF) ht
  intro v hv hs
  rw [rows_zero, (shift_deriv p (hf _ hx.1)).fderiv] at hs
  obtain ⟨w, hw, he⟩ := tangent_surj i r y v (by rwa [hy]) (by rwa [hy])
    (((fderiv ℂ F x + lin p.2) v i).re)
  have hz : w = 0 := edge_inj i r hF hd (by rw [hy, hw, he]; exact hs)
  rw [← hw, hz, map_zero]

end

end SharpLN.Annular.Ray
