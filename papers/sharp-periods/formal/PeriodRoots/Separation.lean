module

public import PeriodRoots.Labels

@[expose] public section

/-!
# The generic inverse separates all complex roots
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset MvPolynomial SharpPeriods.Horizontal

variable {d q r : ℕ} {s : Connection.Coeffs 1 d q}

def atPoint (z : ℂ) : CP 1 →+* ℂ := eval (fun _ => z)

theorem at_root (z w : ℂ) : atPoint z (root w) = z-w := by simp [atPoint,root]

theorem at_const (z w : ℂ) : atPoint z (C w) = w := eval_C ..

def labelPoly (s : Connection.Coeffs 1 d q) (a : Fin q) := up 1 (Connection.poly s a)

theorem cardinal_field (hs : good s) (i : Fin q) (z : ℂ) :
    ∃ u : ℂ, ∀ a, atPoint z (labelPoly s a) = 0 →
      z * u * atPoint z (pderiv 0 (labelPoly s a)) = if a = i then 1 else 0 := by
  obtain ⟨T,ht⟩ := hs.2
  let g := Transport.oneLabel 1 i
  have hg (a) : (g a).totalDegree ≤ Connection.cutoff 1 d q := by
    by_cases h : a = i <;> simp [g,Transport.oneLabel,h]
  obtain ⟨v,_,hv⟩ := T.reaches s ht g hg
  refine ⟨atPoint z (up 1 (v (.inl 0))),fun a ha => ?_⟩
  have he : Connection.balance (Connection.poly s) v a = g a := congrFun hv a
  rw [Connection.balance_eq,Connection.action_eq,Fin.sum_univ_one] at he
  have hp := congrArg (fun p => atPoint z (up 1 p)) he
  have hx : atPoint z (up 1 (X 0)) = z := by simp [atPoint,up]
  unfold labelPoly at ha ⊢
  simp only [Connection.field,map_add,map_mul,hx,ha,mul_zero,add_zero,up_deriv] at hp
  by_cases h : a = i <;> simpa [g,Transport.oneLabel,h] using hp

theorem simple (hs : good s) {z : ℂ} {i : Fin q} (h : atPoint z (labelPoly s i) = 0) :
    z ≠ 0 ∧ atPoint z (pderiv 0 (labelPoly s i)) ≠ 0 := by
  obtain ⟨u,hu⟩ := cardinal_field hs i z
  have he := hu i h
  simp only [ite_true] at he
  exact ⟨fun hn => by rw [hn,zero_mul,zero_mul] at he; exact zero_ne_one he,
    fun hn => by rw [hn,mul_zero] at he; exact zero_ne_one he⟩

theorem separate (hs : good s) {z : ℂ} {i j : Fin q}
    (hi : atPoint z (labelPoly s i) = 0) (hj : atPoint z (labelPoly s j) = 0) : i = j := by
  by_contra hn
  obtain ⟨u,hu⟩ := cardinal_field hs i z
  have h₁ := hu i hi
  have h₂ := hu j hj
  rw [ite_eq_right (Ne.symm hn)] at h₂
  rw [(mul_eq_zero.mp h₂).resolve_right (simple hs hj).2,zero_mul,ite_eq_left rfl] at h₁
  exact zero_ne_one h₁

variable {L : Fin r → Fin q} {z : Space r} {c : Space q}

theorem at_factors (w : ℂ) (t : Finset (Fin r)) :
    atPoint w (factors z t) = ∏ j ∈ t, (w - z j) := by simp [factors,at_root]

theorem has_root (i : Fin r) {t : Finset (Fin r)} (h : i ∈ t) :
    atPoint (z i) (factors z t) = 0 := by
  rw [at_factors]
  exact prod_eq_zero h (sub_self _)

theorem Represents.vanish (h : Represents L s z c) (i : Fin r) :
    atPoint (z i) (labelPoly s (L i)) = 0 := by
  rw [labelPoly,h,labels,map_mul,has_root i (by simp [block]),mul_zero]

theorem Represents.distinct (h : Represents L s z c) (hs : good s) : Function.Injective z := by
  intro i j he
  by_contra hn
  have hi := h.vanish i
  have hj := h.vanish j
  rw [← he] at hj
  have ha := separate hs hi hj
  have hp := (simple hs hi).2
  let t := block L (L i)
  have hm : i ∈ t := by simp [t,block]
  have hk : j ∈ t.erase i := by simp [t,block,ha,Ne.symm hn]
  have hg : atPoint (z i) (factors z (t.erase i)) = 0 := by rw [he,has_root j hk]
  apply hp
  rw [labelPoly,h,labels,factor_out z t i hm]
  simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,at_root,sub_self,hg,
    zero_mul,mul_zero,add_zero]

end SharpPeriods.Roots
