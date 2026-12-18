module

public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.FDeriv.Linear

@[expose] public section

/-!
# The real-line case of Lemma 2.1

Here the source and projected target have dimension one. The intermediate
space can be any real normed space. The complexity of a sign description
bounds the number and degrees of the polynomials. No bound on their
coefficients, the size of `B`, or derivatives of `A` is used.
-/

namespace SharpLN.Line

open Set

set_option autoImplicit false

noncomputable section

/-- Arbitrary Boolean combinations of polynomial sign conditions have this
invariance. Zero, positive and negative are the three possible signs. -/
def SignDetermined (P : Finset (Polynomial ℝ)) (S : Set ℝ) : Prop :=
  ∀ x y, (∀ p ∈ P, (p.eval x = 0 ↔ p.eval y = 0) ∧ (0 < p.eval x ↔ 0 < p.eval y)) →
    (x ∈ S ↔ y ∈ S)

/-- All distinct real roots of the nonzero test polynomials. -/
def cuts (P : Finset (Polynomial ℝ)) : Finset ℝ :=
  P.biUnion (fun p => p.roots.toFinset)

theorem cuts_card_le (P : Finset (Polynomial ℝ)) (D : ℕ) (hP : P.card ≤ D)
    (hd : ∀ p ∈ P, p.natDegree ≤ D) : (cuts P).card ≤ D^2 := by
  calc
    (cuts P).card ≤ ∑ p ∈ P, p.roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, D := Finset.sum_le_sum (fun p hp =>
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans (hd p hp)))
    _ = P.card * D := by simp
    _ ≤ D^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hP

/-- If no cut occurs on the closed interval, membership agrees at its ends. -/
theorem same_label {P : Finset (Polynomial ℝ)} {S : Set ℝ} (hs : SignDetermined P S)
    {x y : ℝ} (hxy : x ≤ y) (hc : ∀ z ∈ Icc x y, z ∉ cuts P) :
    x ∈ S ↔ y ∈ S := by
  apply hs
  intro p hp
  by_cases hz : p = 0
  · simp [hz]
  have hne : ∀ z ∈ Icc x y, p.eval z ≠ 0 := by
    intro z hzi he
    exact hc z hzi (Finset.mem_biUnion.mpr
      ⟨p, hp, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hz).mpr he)⟩)
  refine ⟨iff_of_false (hne x ⟨le_rfl, hxy⟩) (hne y ⟨hxy, le_rfl⟩), ?_⟩
  constructor
  · intro h
    by_contra! bad
    obtain ⟨z, hzi, he⟩ := intermediate_value_Icc' hxy p.continuousOn ⟨bad, h.le⟩
    exact hne z hzi he
  · intro h
    by_contra! bad
    obtain ⟨z, hzi, he⟩ := intermediate_value_Icc hxy p.continuousOn ⟨bad, h.le⟩
    exact hne z hzi he

/-- Number the open gaps by even numbers and the cut points by odd numbers. -/
def cutIndex (c : Finset ℝ) (x : ℝ) : ℕ :=
  (c.filter (· < x)).card + (c.filter (· ≤ x)).card

theorem cutIndex_le (c : Finset ℝ) (x : ℝ) : cutIndex c x ≤ 2*c.card := by
  have h₁ := Finset.card_filter_le c (· < x)
  have h₂ := Finset.card_filter_le c (· ≤ x)
  unfold cutIndex
  omega

theorem no_cut {c : Finset ℝ} {x y : ℝ} (hxy : x < y) (h : cutIndex c x = cutIndex c y) :
    ∀ z ∈ Icc x y, z ∉ c := by
  have hl : c.filter (· < x) ⊆ c.filter (· < y) := by
    intro u hu
    obtain ⟨huc, hux⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨huc, hux.trans hxy⟩
  have hr : c.filter (· ≤ x) ⊆ c.filter (· ≤ y) := by
    intro u hu
    obtain ⟨huc, hux⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨huc, hux.trans hxy.le⟩
  unfold cutIndex at h
  have h₁ := Finset.card_le_card hl
  have h₂ := Finset.card_le_card hr
  have el := Finset.eq_of_subset_of_card_le hl (by omega)
  have er := Finset.eq_of_subset_of_card_le hr (by omega)
  intro z hz hzc
  have hu : z ∈ c.filter (· ≤ y) := Finset.mem_filter.mpr ⟨hzc, hz.2⟩
  rw [← er] at hu
  have hv : z ∈ c.filter (· < y) :=
    Finset.mem_filter.mpr ⟨hzc, lt_of_le_of_lt (Finset.mem_filter.mp hu).2 hxy⟩
  rw [← el] at hv
  exact (not_lt_of_ge hz.1) (Finset.mem_filter.mp hv).2

/-- A noncritical scalar fiber takes at most one point from each gap
and each cut. Extended cardinality counts an infinite set as infinity. -/
theorem fiber_le {P : Finset (Polynomial ℝ)} {S : Set ℝ} (hs : SignDetermined P S)
    (g : ℝ → ℝ) (hg : ∀ x ∈ S, ContinuousAt g x ∧ deriv g x ≠ 0) (t : ℝ) :
    {x ∈ S | g x = t}.encard ≤ ↑(2*(cuts P).card+1) := by
  let c := cuts P
  let X := {x ∈ S | g x = t}
  have hneq : ∀ x ∈ X, ∀ y ∈ X, x < y → cutIndex c x ≠ cutIndex c y := by
    intro x hx y hy hxy he
    have hnc := no_cut hxy he
    have hsub : Icc x y ⊆ S := by
      intro z hz
      exact (same_label hs hz.1 (fun w hw => hnc w ⟨hw.1, hw.2.trans hz.2⟩)).mp hx.1
    have hcont : ContinuousOn g (Icc x y) :=
      fun z hz => (hg z (hsub hz)).1.continuousWithinAt
    obtain ⟨z, hz, hez⟩ := exists_deriv_eq_zero hxy hcont (hx.2.trans hy.2.symm)
    exact (hg z (hsub ⟨hz.1.le, hz.2.le⟩)).2 hez
  have hi : InjOn (cutIndex c) X := by
    intro x hx y hy he
    rcases lt_trichotomy x y with hl | heq | hr
    · exact (hneq x hx y hy hl he).elim
    · exact heq
    · exact (hneq y hy x hx hr he.symm).elim
  have hm : MapsTo (cutIndex c) X (Finset.range (2*c.card+1) : Set ℕ) :=
    fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (cutIndex_le c x))
  simpa only [encard_coe_eq_coe_finsetCard, Finset.card_range] using
    encard_le_encard_of_injOn hm hi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lemma 2.1 when the source and projected target are real lines.
`B x` is the value of the differential's right factor on the unit tangent.
The angle margin is uniform and the bound is independent of its size. -/
theorem factorized_fiber_le (P : Finset (Polynomial ℝ)) (S : Set ℝ) (D : ℕ)
    (hP : P.card ≤ D) (hd : ∀ p ∈ P, p.natDegree ≤ D) (hs : SignDetermined P S)
    (H B : ℝ → E) (A : ℝ → E →L[ℝ] E) (L : E →L[ℝ] ℝ)
    (hL : ∀ w, ‖L w‖ ≤ ‖w‖) (b η : ℝ) (hη : η < b)
    (hA : ∀ x ∈ S, ‖A x - ContinuousLinearMap.id ℝ E‖ ≤ η)
    (hB : ∀ x ∈ S, B x ≠ 0 ∧ b * ‖B x‖ ≤ ‖L (B x)‖)
    (hderiv : ∀ x ∈ S, HasDerivAt H (A x (B x)) x) (t : ℝ) :
    {x ∈ S | L (H x) = t}.encard ≤ ↑(2*D^2 + 1 : ℕ) := by
  have hg : ∀ x ∈ S, ContinuousAt (L ∘ H) x ∧ deriv (L ∘ H) x ≠ 0 := by
    intro x hx
    have he := L.hasFDerivAt.comp_hasDerivAt x (hderiv x hx)
    refine ⟨he.continuousAt, ?_⟩
    rw [he.deriv]
    intro ha
    have heq : ‖L (A x (B x) - B x)‖ = ‖L (B x)‖ := by
      rw [map_sub, ha, zero_sub, norm_neg]
    have hb := hB x hx
    have hc : b * ‖B x‖ ≤ η * ‖B x‖ := calc
      _ ≤ ‖L (B x)‖ := hb.2
      _ = ‖L (A x (B x) - B x)‖ := heq.symm
      _ ≤ ‖A x (B x) - B x‖ := hL _
      _ ≤ ‖A x - ContinuousLinearMap.id ℝ E‖ * ‖B x‖ :=
        (A x - ContinuousLinearMap.id ℝ E).le_opNorm (B x)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hA x hx) (norm_nonneg _)
    exact (mul_lt_mul_of_pos_right hη (norm_pos_iff.mpr hb.1)).not_ge hc
  refine (fiber_le hs (L ∘ H) hg t).trans ?_
  have hh := cuts_card_le P D hP hd
  exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 hh) 1

end

end SharpLN.Line
