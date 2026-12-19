module

public import SharpLN.DeepProducts
import Mathlib.Data.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Log modulus on a product of deep cores and small discs

The integral exponents are uniform over the buffered product.
A small disc in a logarithmic coordinate pays for its relative
diameter, without any lower bound on its center.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Deep

noncomputable section

open Set Function DeepLog

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : Product ι} {l R : ℝ} {k B : ℕ} (G : Chain A l k B) (H : Poly ι k)
  {M D γ ε : ℝ} (U : ι → Set ℂ)

omit [Fintype ι] in
private theorem update_mem {z : ι → ℂ} (hz : z ∈ univ.pi U) {i : ι} {t : ℂ}
    (ht : t ∈ U i) : update z i t ∈ univ.pi U := by
  intro j _
  by_cases h : j = i
  · subst j; simpa using ht
  · simpa [update_of_ne h] using hz j (mem_univ _)

private theorem telescope (F : (ι → ℂ) → ℝ)
    (h : ∀ z ∈ univ.pi U, ∀ i t, t ∈ U i → |F (update z i t) - F z| ≤ ε)
    {x y : ι → ℂ} (hx : x ∈ univ.pi U) (hy : y ∈ univ.pi U) :
    |F y - F x| ≤ Fintype.card ι * ε := by
  classical
  have hp (s : Finset ι) : s.piecewise y x ∈ univ.pi U := by
    intro i _
    by_cases hi : i ∈ s
    · simpa [Finset.piecewise, hi] using hy i (mem_univ _)
    · simpa [Finset.piecewise, hi] using hx i (mem_univ _)
  have ht (s : Finset ι) : |F (s.piecewise y x) - F x| ≤ s.card * ε := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.piecewise_insert, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      refine (abs_sub_le _ (F (s.piecewise y x)) _).trans ?_
      have hh := h _ (hp s) i (y i) (hy i (mem_univ _))
      linarith
  simpa using ht Finset.univ

def value (z : ι → ℂ) := Real.log ‖onGraph H G.val z‖

/-- The whole segment is in the slice. Its length is bounded
relative to the frame weight at every point of the segment. -/
def Small (A : Product ι) (i : ι) (S : Set ℂ) (γ : ℝ) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, line x (y - x) t ∈ S) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ w ∈ S, ‖y - x‖ ≤ γ * ‖if i ∈ A.euler then w else 1‖)

variable {U}

theorem small_variation (hU : univ.pi U ⊆ A.P R) (hl : R < l)
    (hn : ∀ z ∈ A.P R, onGraph H G.val z ≠ 0) {i : ι}
    (hb : ∀ z ∈ A.P R, ‖A.D i (onGraph H G.val) z / onGraph H G.val z‖ ≤ M)
    (hs : Small A i (U i) γ) (hg : 0 ≤ γ) {z : ι → ℂ} (hz : z ∈ univ.pi U) {w : ℂ} (hw : w ∈ U i) :
    |value G H (update z i w) - value G H z| ≤ γ * M := by
  let x := z i
  let v := w - x
  let f := fun t => onGraph H G.val (update z i t)
  have hx : x ∈ U i := hz i (mem_univ _)
  have ht (t : ℝ) (h : t ∈ Icc 0 1) := hs.1 x hx w hw t h
  have hw' (t : ℝ) (h : t ∈ Icc 0 1) := hU (update_mem U hz (ht t h))
  have hd (t : ℝ) (h : t ∈ Icc 0 1) : DifferentiableAt ℂ f (line x v t) := by
    have hp := A.K_subset_P hl (A.P_subset_K _ (hw' t h))
    have hdiff := coordinate_diff (G.onGraph_diff H hp) i
    simpa only [update_self, update_idem] using hdiff
  have he (t : ℝ) (h : t ∈ Icc 0 1) : ‖logRate f (line x v t) * v‖ ≤ γ * M := by
    let u := line x v t
    let a : ℂ := if i ∈ A.euler then u else 1
    have hbound : ‖a‖ * ‖logRate f u‖ ≤ M := by
      have h₁ := hb _ (hw' t h)
      simp only [Product.D, update_self, update_idem, mul_div_assoc, norm_mul] at h₁
      exact h₁
    have hs' : ‖v‖ ≤ γ * ‖a‖ := hs.2 x hx w hw u (ht t h)
    rw [norm_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_right hs' (norm_nonneg _)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbound hg)
  have hdiff (t : ℝ) (h : t ∈ Icc 0 1) :
      HasDerivAt (defect f 0 ∘ line x v) (logRate f (line x v t) * v).re t := by
    simpa only [Int.cast_zero, sub_zero] using line_deriv 0 (hd t h) (hn _ (hw' t h))
  have hbound := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t h => (hdiff t h).hasDerivWithinAt)
    (fun t h => (Complex.abs_re_le_norm _).trans (he t h))
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [defect, line, v, x, f, value, Real.norm_eq_abs] using hbound

/-- A box may mix arbitrarily long deep ranges and ordinary
small discs. Frozen coordinates need no annular restriction
beyond membership in the enlargement. -/
theorem approximation (hR : 1 < R) (hl : R < l)
    (hn : ∀ z ∈ A.P R, onGraph H G.val z ≠ 0)
    (hb : ∀ i z, z ∈ A.P R → ‖A.D i (onGraph H G.val) z / onGraph H G.val z‖ ≤ M)
    (hD : 64 < D) (hM : 0 ≤ M) (hsmall : 512 * M / D ^ 2 < 1 / 2) (hg : 0 ≤ γ)
    (hU : univ.pi U ⊆ A.P R) (S : Finset ι) (hs : S ⊆ A.euler)
    (hdeep : ∀ i ∈ S, ∃ e : Walls.Edge, A.inner i = e.inner ∧
      ∀ w ∈ U i, D ≤ depth e (-Real.log ‖w‖))
    (hdisc : ∀ i ∉ S, Small A i (U i) γ) :
    ∃ (m : ι → ℤ) (b : ℝ), (∀ i, |(m i : ℝ)| ≤ M) ∧ (∀ i ∉ S, m i = 0) ∧
      ∀ z ∈ univ.pi U, |value G H z - (b + ∑ i, (m i : ℝ) * (-Real.log ‖z i‖))| ≤
        Fintype.card ι * max (2048 * M / D) (γ * M) := by
  classical
  let ε := max (2048 * M / D) (γ * M)
  have hi (i : ι) : ∃ m : ℤ, |(m : ℝ)| ≤ M ∧ (i ∉ S → m = 0) ∧
      ∀ z ∈ univ.pi U, ∀ t ∈ U i,
        |(value G H (update z i t) + m * Real.log ‖t‖) -
          (value G H z + m * Real.log ‖z i‖)| ≤ ε := by
    by_cases h : i ∈ S
    · obtain ⟨e, he, ht⟩ := hdeep i h
      obtain ⟨m, hm, ha⟩ := to_center G H (hs h) he hR hl hn (hb i) hD hM hsmall
      refine ⟨m, hm, fun h' => (h' h).elim, ?_⟩
      intro z hz t ht'
      have hbase := hU hz
      have hw : t ≠ 0 := by
        simpa only [update_self] using Product.nonzero (hU (update_mem U hz ht')) (hs h)
      have h₁ := ha z hbase t hw (ht _ ht')
      have h₂ := ha z hbase (z i) (Product.nonzero hbase (hs h)) (ht _ (hz i (mem_univ _)))
      rw [update_eq_self] at h₂
      unfold value
      refine (abs_sub_le _ (defect (test G H i z) m (center e D)) _).trans ?_
      rw [abs_sub_comm (defect _ _ _)]
      exact (add_le_add h₁ h₂).trans (by
        rw [show 1024 * M / D + 1024 * M / D = 2048 * M / D by ring]
        exact le_max_left _ _)
    · refine ⟨0, by simpa using hM, fun _ => rfl, ?_⟩
      intro z hz t ht
      simp only [Int.cast_zero, zero_mul, add_zero]
      exact (small_variation G H hU hl hn (hb i) (hdisc i h) hg hz ht).trans (le_max_right _ _)
  choose m hm hm' ht using hi
  let F := fun z => value G H z + ∑ i, (m i : ℝ) * Real.log ‖z i‖
  have he (z : ι → ℂ) (hz : z ∈ univ.pi U) (i : ι) (w : ℂ) (hw : w ∈ U i) :
      |F (update z i w) - F z| ≤ ε := by
    have hh : (∑ j, (m j : ℝ) * Real.log ‖update z i w j‖) - (∑ j, (m j : ℝ) * Real.log ‖z j‖) =
        m i * Real.log ‖w‖ - m i * Real.log ‖z i‖ := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · rw [update_self]
      · intro j _ hj; rw [update_of_ne hj, sub_self]
      · simp
    convert ht i z hz w hw using 2
    unfold F
    linarith
  by_cases h : (univ.pi U).Nonempty
  swap
  · exact ⟨m, 0, hm, hm', fun z hz => (h ⟨z, hz⟩).elim⟩
  obtain ⟨x, hx⟩ := h
  refine ⟨m, F x, hm, hm', fun z hz => ?_⟩
  have ht := telescope U F he hx hz
  simp only [mul_neg, Finset.sum_neg_distrib]
  change |value G H z - (F x + -_)| ≤ _
  convert ht using 2
  unfold F
  ring

end

end SharpLN.Annular.Deep
