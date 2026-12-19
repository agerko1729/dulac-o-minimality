module

public import SharpLN.WallTests
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Intervening bands over a connected base (§8.2)

On a connected base compatible with a coincidence test, two
walls agree everywhere or have a fixed strict order. The band
between consecutive walls is connected and avoids the relative
boundaries. These arguments do not use definability of the
auxiliary limit sets.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n : ℕ} {B U : Set (RealSpace n)} {f g : RealSpace n → ℝ} {W K : Compact (n+1)}

/-- Coincidence of walls is a controlled projected intersection. -/
theorem wallTest_coincidence
    (hf : (W : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' U = sectionGraph U f)
    (hg : (K : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' U = sectionGraph U g)
    {x : RealSpace n} (hx : x ∈ U) : x ∈ wallTest W K ↔ f x = g x := by
  rw [wallTest_eq hf hx]
  change Fin.snoc x (f x) ∈ (K : Set (RealSpace (n+1))) ↔ _
  have he := Set.ext_iff.mp hg (Fin.snoc x (f x))
  simpa only [sectionGraph, mem_inter_iff, mem_preimage, mem_ofPred_eq,
    Fin.init_snoc, Fin.snoc_last, hx, true_and, and_true] using he

theorem wall_order
    (hf : (W : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' U = sectionGraph U f)
    (hg : (K : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' U = sectionGraph U g)
    (hB : IsConnected B) (hb : B ⊆ U) (hc : ContinuousOn f B) (hd : ContinuousOn g B)
    (h : B ⊆ wallTest W K ∨ Disjoint B (wallTest W K : Set (RealSpace n))) :
    EqOn f g B ∨ (∀ x ∈ B, f x < g x) ∨ (∀ x ∈ B, g x < f x) := by
  rcases h with h | h
  · exact .inl (fun x hx => (wallTest_coincidence hf hg (hb hx)).mp (h hx))
  right
  have hne (x) (hx : x ∈ B) : f x ≠ g x :=
    fun he => Set.disjoint_left.mp h hx ((wallTest_coincidence hf hg (hb hx)).mpr he)
  have hno (x y) (hx : x ∈ B) (hy : y ∈ B) (hl : f x ≤ g x) (hr : g y ≤ f y) : False := by
    let u := fun z => f z - g z
    have he := hB.2.image u (hc.sub hd)
    obtain ⟨z, hz, hz'⟩ := he.Icc_subset (mem_image_of_mem u hx) (mem_image_of_mem u hy)
      (show 0 ∈ Icc (u x) (u y) from ⟨sub_nonpos.mpr hl, sub_nonneg.mpr hr⟩)
    exact hne _ hz (sub_eq_zero.mp hz')
  obtain ⟨x, hx⟩ := hB.1
  rcases lt_or_gt_of_ne (hne x hx) with hl | hr
  · exact .inl (fun y hy => lt_of_not_ge (hno x y hx hy hl.le))
  · exact .inr (fun y hy => lt_of_not_ge (fun hh => hno y x hy hx hh hr.le))

theorem bounded_band_connected (hB : IsConnected B) (hf : ContinuousOn f B) (hg : ContinuousOn g B)
    (ho : ∀ x ∈ B, f x < g x) : IsConnected (band B (some f) (some g)) := by
  let V := B ×ˢ Ioo (0:ℝ) 1
  let p (z : RealSpace n × ℝ) : RealSpace (n+1) :=
    Fin.snoc z.1 (f z.1 + z.2*(g z.1 - f z.1))
  have hV : IsConnected V := hB.prod (isConnected_Ioo zero_lt_one)
  have hp : ContinuousOn p V := by
    apply continuousOn_pi.mpr
    refine Fin.lastCases ?_ (fun i => ?_)
    · simp only [p, Fin.snoc_last]
      have hf' : ContinuousOn (fun z : RealSpace n × ℝ => f z.1) V :=
        hf.comp continuous_fst.continuousOn (fun _ h => h.1)
      have hg' : ContinuousOn (fun z : RealSpace n × ℝ => g z.1) V :=
        hg.comp continuous_fst.continuousOn (fun _ h => h.1)
      exact hf'.add (continuous_snd.continuousOn.mul (hg'.sub hf'))
    · simp only [p, Fin.snoc_castSucc]
      exact ((continuous_apply i).comp continuous_fst).continuousOn
  have he : p '' V = band B (some f) (some g) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x,t⟩, ⟨hx, ht, ht'⟩, rfl⟩
      have hpos := sub_pos.mpr (ho x hx)
      have h₁ := mul_pos ht hpos
      have h₂ := mul_lt_mul_of_pos_right ht' hpos
      simp [p, band, hx]
      constructor <;> linarith
    · intro y hy
      let x := Fin.init y
      let a := y (Fin.last n)
      have h₁ : f x < a := hy.2.1 f rfl
      have h₂ : a < g x := hy.2.2 g rfl
      have hpos := sub_pos.mpr (h₁.trans h₂)
      let t := (a-f x)/(g x-f x)
      have ht : t ∈ Ioo 0 1 := ⟨div_pos (sub_pos.mpr h₁) hpos,
        (div_lt_one hpos).mpr (sub_lt_sub_right h₂ _)⟩
      refine ⟨(x,t), ⟨hy.1, ht⟩, ?_⟩
      have he : f x + t*(g x-f x) = a := by unfold t; rw [div_mul_cancel₀ _ hpos.ne']; linarith
      change Fin.snoc x (f x + t*(g x - f x)) = y
      rw [he]
      exact Fin.snoc_init_self y
  rw [← he]
  exact hV.image _ hp

theorem band_compatible {Q : Set (RealSpace (n+1))} {ι : Type*} (w : ι → RealSpace n → ℝ)
    (hB : IsConnected B) (hf : ContinuousOn f B) (hg : ContinuousOn g B)
    (ho : ∀ x ∈ B, f x < g x) (hb : band B (some f) (some g) ⊆ Q)
    (hwall : (Fin.init ⁻¹' B) ∩ rim Q K ⊆ ⋃ j, sectionGraph B (w j))
    (hgap : ∀ x ∈ B, ∀ j, w j x ≤ f x ∨ g x ≤ w j x) :
    band B (some f) (some g) ⊆ K ∨ Disjoint (band B (some f) (some g)) (K : Set (RealSpace (n+1))) := by
  apply compatible_away_from_rim (bounded_band_connected hB hf hg ho).2 hb
  refine Set.disjoint_left.mpr fun z hz hr => ?_
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hwall ⟨hz.1, hr⟩)
  rcases hgap _ hz.1 j with h | h
  · exact not_lt.mpr (hj.2.le.trans h) (hz.2.1 f rfl)
  · exact not_lt.mpr (h.trans hj.2.ge) (hz.2.2 g rfl)

end

end SharpLN.Presentation
