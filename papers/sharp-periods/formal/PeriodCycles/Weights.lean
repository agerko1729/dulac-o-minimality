module

public import PeriodCycles.Blend

@[expose] public section

/-!
# Recovering weights on a barycentric flag

Remove the minimum positive coordinate on the support,
then repeat on the remaining proper face. This proves
bijectivity for all nonnegative vectors, before restriction
to total mass one.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set

namespace Transport

namespace Flags

open scoped Classical

variable {V : Type} [Fintype V] {x z : Vector (Face V)} {y : Vector V}

theorem blend_zero : blend (0 : Vector (Face V)) = 0 := by simp [blend]

theorem zero_of_blend (hx : 0 ≤ x) (he : blend x = 0) : x = 0 := by
  funext i
  by_contra h
  obtain ⟨j,hj⟩ := i.2
  have hn := face_sub hx h hj
  simp [he] at hn

theorem blend_add (x z : Vector (Face V)) : blend (x+z) = blend x + blend z := by
  simp only [blend,Pi.add_apply,add_smul,Finset.sum_add_distrib]

def spot (i : V) (r : ℝ) : Vector V := fun j => if j=i then r else 0

theorem blend_spot (F : Face V) (r : ℝ) : blend (spot F r) = r • center F := by
  simp [blend,spot,ite_smul]

omit [Fintype V] in
theorem erase_add_spot (y : Vector V) (i : V) : erase y i + spot i (y i) = y := by
  ext j
  by_cases h : j=i <;> simp [erase,spot,h]

omit [Fintype V] in
theorem erase_nonneg (hy : 0 ≤ y) (i : V) : 0 ≤ erase y i := by
  intro j
  have h' : 0 ≤ y j := hy j
  by_cases h : j=i <;> simp [erase,h,h']

omit [Fintype V] in
theorem erase_ordered [PartialOrder V] (hy : Ordered y) (i : V) : Ordered (erase y i) :=
  fun j k hj hk => hy j k (erase_ne.mp hj).2 (erase_ne.mp hk).2

theorem erase_card {i : V} (hi : y i ≠ 0) : (support (erase y i)).card < (support y).card := by
  have he : support (erase y i) = (support y).erase i := by
    ext j
    simp only [mem_support,erase_ne,Finset.mem_erase]
  rw [he]
  exact Finset.card_erase_lt_of_mem ((mem_support _).mpr hi)

theorem last_weight (hx : 0 ≤ x) (ox : Ordered x) (hz : 0 ≤ z) (oz : Ordered z)
    (he : blend x = blend z) {F : Face V} (hF : Last x F) (hG : Last z F) : x F = z F := by
  obtain ⟨i,hi,he'⟩ := attained ox hF
  obtain ⟨j,hj,he''⟩ := attained oz hG
  have h := weight_le hx F j hj
  have h' := weight_le hz F i hi
  rw [he,he''] at h
  rw [← he,he'] at h'
  exact mul_right_cancel₀ (inv_ne_zero (card_pos F).ne') (le_antisymm h h')

theorem blend_inj (hx : 0 ≤ x) (ox : Ordered x) (hz : 0 ≤ z) (oz : Ordered z)
    (he : blend x = blend z) : x = z := by
  induction en : (support x).card using Nat.strong_induction_on generalizing x z with
  | h n ih =>
    by_cases h0 : x = 0
    · rw [h0,blend_zero] at he
      exact h0.trans (zero_of_blend hz he.symm).symm
    have h0' : z ≠ 0 := by
      intro h
      rw [h,blend_zero] at he
      exact h0 (zero_of_blend hx he)
    obtain ⟨F,hF⟩ := last_of_ne_zero ox h0
    obtain ⟨G,hG⟩ := last_of_ne_zero oz h0'
    have he' : G = F := Subtype.ext (by rw [← last_support hz hG,← last_support hx hF,he])
    subst G
    have hw := last_weight hx ox hz oz he hF hG
    have he'' : blend (erase x F) = blend (erase z F) := by
      apply add_right_cancel (b := blend (spot F (x F)))
      rw [← blend_add,erase_add_spot,hw,← blend_add,erase_add_spot,he]
    have hh := ih _ (by rw [← en]; exact erase_card hF.1) (erase_nonneg hx F) (erase_ordered ox F)
      (erase_nonneg hz F) (erase_ordered oz F) he'' rfl
    exact (erase_add_spot x F).symm.trans ((congrArg₂ (· + ·) hh (congrArg (spot F) hw)).trans
      (erase_add_spot z F))

theorem blend_surj (hy : 0 ≤ y) : ∃ x, 0 ≤ x ∧ Ordered x ∧ blend x = y := by
  induction en : (support y).card using Nat.strong_induction_on generalizing y with
  | h n ih =>
    by_cases h0 : y = 0
    · exact ⟨0,le_rfl,by simp [Ordered],blend_zero.trans h0.symm⟩
    let F : Face V := ⟨support y,support_nonempty h0⟩
    obtain ⟨i,hi,hm⟩ := F.val.exists_min_image y F.property
    let u := spot F (y i * (F.val.card : ℝ))
    let v := y - blend u
    have hu : 0 ≤ u := by
      intro j
      simp only [u,spot,Pi.zero_apply]
      split
      · exact mul_nonneg (hy i) (card_pos F).le
      · exact le_rfl
    have hu' (j : V) : blend u j = if j ∈ F.val then y i else 0 := by
      rw [show blend u = _ from blend_spot F _,Pi.smul_apply,smul_eq_mul,center]
      split <;> simp [(card_pos F).ne']
    have hv : 0 ≤ v := by
      intro j
      change 0 ≤ y j - blend u j
      rw [hu',sub_nonneg]
      split
      · exact hm _ ‹_›
      · exact hy j
    have hv' : support v ⊆ support y := by
      intro j hj
      by_contra hn
      have hn' : j ∉ F.val := hn
      have he : y j = 0 := not_ne_iff.mp (mt (mem_support _).mpr hn)
      simp [v,hu',hn',he] at hj
    have hi' : i ∉ support v := by simp [v,hu',hi]
    have hs : (support v).card < n := by
      rw [← en]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hv',fun h => hi' (h.symm ▸ hi)⟩)
    obtain ⟨z,hz,oz,he⟩ := ih _ hs hv rfl
    have hG (G : Face V) (h : z G ≠ 0) : G ≤ F := by
      have hh := face_sub hz h
      rw [he] at hh
      exact hh.trans hv'
    have ho (G : Face V) (h : (z+u) G ≠ 0) : G = F ∨ z G ≠ 0 := by
      by_cases he' : G=F
      · exact .inl he'
      exact .inr (by simpa [u,spot,he'] using h)
    refine ⟨z+u,add_nonneg hz hu,?_,?_⟩
    · intro j k hj hk
      rcases ho j hj with rfl | hj <;> rcases ho k hk with rfl | hk
      · exact .inl le_rfl
      · exact .inr (hG _ hk)
      · exact .inl (hG _ hj)
      · exact oz _ _ hj hk
    · rw [blend_add,he]
      exact sub_add_cancel _ _

end Flags

end Transport

end SharpPeriods.Cycles
