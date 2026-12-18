import Short.Descent

/-!
# Triangular polynomial substitutions

Checking the weight-lowering condition on variables suffices. This
argument works over all commutative rings, including quotient rings.
-/

noncomputable section

open MvPolynomial
open scoped Pointwise

namespace Short.Descent

variable {σ R B : Type*} [CommRing R]
variable (W : B → σ → ℕ) (S : B → MvPolynomial σ R →ₐ[R] MvPolynomial σ R)

def LowersVariables : Prop :=
  ∀ (i : B) (x : σ) (b : σ →₀ ℕ), b ∈ (S i (X x) - X x).support →
    Finsupp.weight (W i) b < W i x ∧ ∀ j ≠ i, Finsupp.weight (W j) b = W j x

variable {W S}

lemma LowersVariables.weak (h : LowersVariables W S) (i : B) (x : σ) (b : σ →₀ ℕ)
    (hb : b ∈ (S i (X x)).support) :
    Finsupp.weight (W i) b ≤ W i x ∧ ∀ j ≠ i, Finsupp.weight (W j) b = W j x := by
  by_cases hs : b ∈ (X x : MvPolynomial σ R).support
  · have he (j : B) : Finsupp.weight (W j) b = W j x :=
      isWeightedHomogeneous_X R (W j) x (mem_support_iff.mp hs)
    exact ⟨(he i).le, fun j _ => he j⟩
  have h0 : (X x : MvPolynomial σ R).coeff b = 0 := by simpa [mem_support_iff] using hs
  obtain ⟨hl, he⟩ := h i x b (by simpa [mem_support_iff, h0] using hb)
  exact ⟨hl.le, he⟩

theorem LowersVariables.lowers (h : LowersVariables W S) :
    Lowers W (fun i p => S i p) := by
  classical
  intro i p b hb
  let OK (f : MvPolynomial σ R) : Prop :=
    ∀ x ∈ (S i f - f).support, ∃ a ∈ f.support,
      Finsupp.weight (W i) x < Finsupp.weight (W i) a ∧
      ∀ j ≠ i, Finsupp.weight (W j) x = Finsupp.weight (W j) a
  have hm (a : σ →₀ ℕ) (c : R) : OK (monomial a c) := by
    refine induction_on_monomial (motive := OK) ?_ ?_ a c
    · intro r
      simp [OK]
    · intro f v ih x hx
      have he : S i (f * X v) - f * X v =
          (S i f - f) * S i (X v) + f * (S i (X v) - X v) := by
        rw [map_mul]
        ring
      rw [he] at hx
      have hs {a : σ →₀ ℕ} (ha : a ∈ f.support) :
          a + Finsupp.single v 1 ∈ (f * X v).support := by
        simpa [mem_support_iff] using ha
      rcases Finset.mem_union.mp (support_add hx) with hx | hx
      · obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
        obtain ⟨a, ha, hl, he'⟩ := ih y hy
        obtain ⟨hl', he''⟩ := h.weak i v z hz
        refine ⟨a + Finsupp.single v 1, hs ha, ?_, fun j hji => ?_⟩
        · simpa [map_add, Finsupp.weight_single] using add_lt_add_of_lt_of_le hl hl'
        · simp [map_add, Finsupp.weight_single, he' j hji, he'' j hji]
      · obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
        obtain ⟨hl, he'⟩ := h i v z hz
        refine ⟨y + Finsupp.single v 1, hs hy, ?_, fun j hji => ?_⟩
        · simpa [map_add, Finsupp.weight_single] using hl
        · simp [map_add, Finsupp.weight_single, he' j hji]
  have he : S i p - p = ∑ a ∈ p.support,
      (S i (monomial a (p.coeff a)) - monomial a (p.coeff a)) := by
    rw [Finset.sum_sub_distrib, ← map_sum, ← p.as_sum]
  change b ∈ (S i p - p).support at hb
  rw [mem_support_iff, he, coeff_sum] at hb
  obtain ⟨a, ha, ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  obtain ⟨a', ha'', hlt, hj⟩ := hm a (p.coeff a) b (mem_support_iff.mpr ha')
  have he' : a' = a := Finset.mem_singleton.mp (support_monomial_subset ha'')
  subst a'
  exact ⟨a, ha, hlt, hj⟩

end Short.Descent
