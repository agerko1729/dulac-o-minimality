module

public import PeriodConnection.Lower

@[expose] public section

/-!
# Finite generation of polynomial moments

All moments reduce to the same bounded monomials. Each degree
step adds a fixed parameter cost. The reduced coefficients are
independent of the particular period functional.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


variable {m n : ℕ}

def mon (e : Power m n) : Poly m := monomial e.1 1

theorem mon_small (e : Power m n) : (mon e).totalDegree ≤ n :=
  (totalDegree_monomial_le _ _).trans e.prop

theorem expand_poly (p : Poly m) (h : p.totalDegree ≤ n) :
    p = ∑ e : Power m n, p.coeff e.val • mon e := by
  conv_lhs => rw [← poly_rep (fun _ : Fin 1 => p) (fun _ => h) 0, poly]
  simp [coefficients, mon, smul_monomial]

theorem linear_expand (p : Poly m) (h : p.totalDegree ≤ n) (μ : Poly m →ₗ[ℝ] ℝ) :
    μ p = ∑ e : Power m n, p.coeff e.val * μ (mon e) := by
  conv_lhs => rw [expand_poly p h, map_sum]
  simp only [map_smul, smul_eq_mul]

namespace Pivot

variable {d q a : ℕ} (T : Pivot m d q) (hd : 0 < d) (hp : 0 < m+q)

include hd hp

theorem lower_step {p : Place m d q → Poly m} (hn : cutoff m d q ≤ n) (h : Shape p (n+1) a) :
    ∃ r, Shape r n (a+fee m d q) ∧ T.Agrees p r := by
  choose g hg he using T.lower_one hd hp hn
  refine ⟨fun z => ∑ e, (p z).coeff e.val • g e z,
    Shape.sum univ (fun e _ => Shape.scale (h.coeff e.1) (hg e)), ?_⟩
  intro s hs μ hμ
  rw [linear_expand (p _) (h.degree _) μ, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl (fun e _ => congrArg _ (he e s hs μ hμ))

theorem reduce (k : ℕ) {p : Place m d q → Poly m} (h : Shape p (cutoff m d q+k) a) :
    ∃ r, Shape r (cutoff m d q) (a+k*fee m d q) ∧ T.Agrees p r := by
  induction k generalizing a p with
  | zero => exact ⟨p, by simpa using h, fun _ _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨v, hv, he⟩ := T.lower_step hd hp (Nat.le_add_right _ _) h
    obtain ⟨r, hr, he'⟩ := ih hv
    refine ⟨r, hr.mono le_rfl ?_, fun s hs μ hμ => (he s hs μ hμ).trans (he' s hs μ hμ)⟩
    rw [Nat.succ_mul]
    omega

theorem finite_moments {k : ℕ} {u : Place m d q → Poly m} (hu : Shape u k a) :
    ∃ c : Power m (cutoff m d q) → Place m d q → ℝ,
      (∀ i, Param (c i) (a+k*fee m d q)) ∧
      ∀ s ∈ T.regular, ∀ (μ : Poly m →ₗ[ℝ] ℝ), Invariant (poly s) μ →
        μ (u (T.lift s)) = ∑ i, c i (T.lift s) * μ (mon i) := by
  obtain ⟨r, hr, he⟩ := T.reduce hd hp k (hu.mono (Nat.le_add_left _ _) le_rfl)
  exact ⟨fun i z => (r z).coeff i.1, fun _ => hr.coeff _,
    fun s hs μ hμ => (he s hs μ hμ).trans (linear_expand _ (hr.degree _) μ)⟩

theorem determined (s : Coeffs m d q) (hs : s ∈ T.regular)
    (μ ν : Poly m →ₗ[ℝ] ℝ) (hμ : Invariant (poly s) μ) (hν : Invariant (poly s) ν)
    (he : ∀ i : Power m (cutoff m d q), μ (mon i) = ν (mon i)) : μ = ν := by
  apply LinearMap.ext
  intro p
  obtain ⟨_, _, h⟩ := T.finite_moments hd hp (Shape.constant (a := 0) p le_rfl)
  rw [h s hs μ hμ, h s hs ν hν]
  simp only [he]

end Pivot

end SharpPeriods.Connection
