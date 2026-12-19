module

public import SharpLN.RegularGradient
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# From regular gradients to component counts

Each component in a finite sample supplies a minimum of a common
perturbation. One linear term works for an entire sequence of scales.
The compact barrier may depend on the sample.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Morse

open Set Function Filter
open scoped Topology

noncomputable section

variable {n N k : ℕ} {U : Set (R n)}

/-- One uniform bound for regular gradient values suffices. -/
theorem level_sample (hU : IsOpen U) {C S : Set U} (hc : IsCompact C)
    (x : Fin k → S) (hi : Injective (fun i => ConnectedComponents.mk (x i)))
    (f g : R n → ℝ) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hn : ∀ y ∈ U, 0 ≤ f y)
    (hx : ∀ i, (x i).val ∈ C ∧ f (x i).val.val = 0 ∧ 0 < g (x i).val.val)
    (hs : ∀ y ∈ C, f y.val = 0 → 0 < g y.val → y ∈ S ∩ interior C)
    (hd : ∀ t, 0 < t → ∀ y ∈ U, DifferentiableAt ℝ (tilt f g t) y ∧
      DifferentiableAt ℝ (jet (tilt f g t)) y)
    (hb : ∀ t, 0 < t → ∀ a, (regular U (jet (tilt f g t)) a).encard ≤ (N : ℕ∞)) :
    k ≤ N := by
  let t := fun i : ℕ => 1 / ((i : ℝ) + 1)
  have ht (i : ℕ) : 0 < t i := one_div_pos.mpr (by positivity)
  have ht' : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ht⟩
  obtain ⟨a, ha⟩ := common_value (fun i => jet (tilt f g (t i)))
    (fun i y hy => (hd _ (ht i) y hy).2)
  let h (s : ℝ) (y : U) := g y.val + s * linear a y.val
  have hh : Continuous (uncurry h) :=
    (hg.domRestrict.comp continuous_snd).add (continuous_fst.mul
      (((linear a).continuous.comp continuous_subtype_val).comp continuous_snd))
  have hmin := Minima.level_sample hc hf.domRestrict (fun y : U => hn y.val y.prop)
    hh x hi (by simpa only [h, zero_mul, add_zero, domRestrict_apply] using hx)
    (by simpa only [h, zero_mul, add_zero, domRestrict_apply] using hs)
  obtain ⟨i, hsize⟩ := (ht'.eventually hmin).exists
  let M : Set U := {y | IsLocalMin (Minima.tilted (U.domRestrict f) h (t i)) y}
  have sub : Subtype.val '' M ⊆ regular U (jet (tilt f g (t i))) a := by
    rintro _ ⟨y, hy, rfl⟩
    apply ha i y.val y.prop
    apply at_min (ht i) (hd _ (ht i) _ y.prop).1
    unfold IsLocalMin
    rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq y]
    exact hy
  have he : (k : ℕ∞) ≤ (N : ℕ∞) :=
    calc
      _ ≤ M.encard := hsize
      _ = (Subtype.val '' M).encard := (Subtype.val_injective.encard_image M).symm
      _ ≤ _ := (encard_mono sub).trans (hb _ (ht i) a)
  exact_mod_cast he

end
end SharpLN.Morse
