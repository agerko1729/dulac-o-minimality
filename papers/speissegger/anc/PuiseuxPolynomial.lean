module
public import Speissegger.Descent.Polynomial

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

open Descent

variable {k : ℕ} {a : Fin k → ℝ} {b v : ℝ}

theorem low_term (ha : a ≠ 0) (v : ℝ) : ∃ j < k, iteratedDeriv j (poly a 0) v ≠ 0 := by
  classical
  let s := Finset.univ.filter fun i => a i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! hn
      exact ha (funext hn)
    exact ⟨i,by simp [s,hi]⟩
  obtain ⟨i,hi,hm⟩ := s.exists_max_image Fin.val hs
  refine ⟨i.val,i.isLt,?_⟩
  rw [poly_jet,mul_zero,add_zero,Finset.sum_eq_single i]
  · rw [iteratedDeriv_pow,Nat.descFactorial_self,Nat.sub_self,pow_zero,mul_one]
    exact mul_ne_zero (Finset.mem_filter.mp hi).2 (by exact_mod_cast Nat.factorial_ne_zero _)
  · intro j _ hn
    by_cases hz : a j = 0
    · rw [hz,zero_mul]
    have hj := hm j (show j ∈ s by simp [s,hz])
    rw [past (lt_of_le_of_ne hj (fun h => hn (Fin.ext h))),mul_zero]
  · simp

/-- At a nonzero state, failure of strict descent forces both the
top and penultimate terms to survive. -/
theorem polynomial_order (hk : 0 < k) (hv : v ≠ 0) (hu : a ≠ 0 ∨ b ≠ 0)
    {F : ℝ × ℝ → ℝ} (hi : ∀ t, F (0,t) = poly a b t) :
    ∃ j, Order F 0 v j ∧ (j < k ∨ (j = k ∧ b ≠ 0 ∧ ∃ i, i.val+1 = k ∧ a i ≠ 0)) := by
  have he (j) : jet F j (0,v) = iteratedDeriv j (poly a b) v := by
    change iteratedDeriv j _ _ = _
    rw [funext hi]
  by_cases hb : b = 0
  · subst b
    obtain ⟨j,hj,h⟩ := low_term (hu.resolve_right (by simp)) v
    obtain ⟨i,hi,ho⟩ := exists_order_le ((he j).symm ▸ h)
    exact ⟨i,ho,.inl (hi.trans_lt hj)⟩
  have h : jet F k (0,v) ≠ 0 := by
    rw [he,poly_jet_top]
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k) hb
  obtain ⟨j,hj,ho⟩ := exists_order_le h
  refine ⟨j,ho,?_⟩
  rcases hj.lt_or_eq with hl | rfl
  · exact .inl hl
  right
  refine ⟨rfl,hb,?_⟩
  by_contra! h
  have hz := ho.lower (j-1) (by omega)
  rw [he,poly_jet_before hk h] at hz
  have hd : j.descFactorial (j-1) ≠ 0 := fun he => by
    have := Nat.descFactorial_eq_zero_iff_lt.mp he
    omega
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hd) hv) hb hz

end Speissegger.Puiseux
