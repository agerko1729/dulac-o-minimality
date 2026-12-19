module

public import PeriodDlog.Products

@[expose] public section

/-!
# Euler derivatives of coordinate monomials
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Dlog

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Finset MvPolynomial Set Filter SharpPeriods.AlgebraicChart SharpPeriods.Horizontal

variable {p : ℕ} (v : Space p) (k : Fin p)

def delta (f : Space p → ℂ) := v k * direction k f v

theorem delta_mul {f g : Space p → ℂ} (hf : DifferentiableAt ℂ f v)
    (hg : DifferentiableAt ℂ g v) :
    delta v k (fun x => f x * g x) = delta v k f * g v + f v * delta v k g := by
  rw [delta,direction_mul hf hg]
  unfold delta
  ring

theorem delta_eval (P : CPoly p) : delta v k (fun x => eval x P) = eval v (X k * pderiv k P) := by
  rw [delta,direction_eval,map_mul,eval_X]

def indicator (i : ℕ) (k : Fin p) : ℂ := if i ≤ k.val then 1 else 0

theorem suffix_rule (i : ℕ) (h : i ≤ p) :
    X k * pderiv k (suffix p i) = C (indicator i k) * suffix p i := by
  induction h using Nat.decreasingInduction with
  | self => simp [suffix_end,indicator,k.isLt.not_ge]
  | of_succ i hi ih =>
    let j : Fin p := ⟨i,hi⟩
    rw [suffix_succ j, Derivation.leibniz]
    simp only [smul_eq_mul]
    change X k * (X j * pderiv k (suffix p (i+1)) + suffix p (i+1) * pderiv k (X j)) = _
    rw [mul_add, mul_left_comm (X k), ih]
    by_cases he : j = k
    · have hki : k.val = i := congrArg Fin.val he.symm
      rw [he]
      simp [indicator,hki,mul_comm]
    · have hn : i ≠ k.val := fun hh => he (Fin.ext hh)
      have hu : indicator (i+1) k = indicator i k := by
        unfold indicator
        simp only [show (i+1 ≤ k.val) ↔ (i ≤ k.val) by omega]
      rw [hu]
      simp [he,mul_left_comm,show j.val = i from rfl]

theorem suffix_delta (i : ℕ) (h : i ≤ p) :
    delta v k (fun x => eval x (suffix p i)) = indicator i k * eval v (suffix p i) := by
  rw [delta_eval,suffix_rule _ _ h,map_mul,eval_C]

theorem delta_const (c : ℂ) : delta v k (fun _ => c) = 0 := by
  simp [delta,direction]

theorem delta_sum {ι : Type} [Fintype ι] (g : ι → Space p → ℂ)
    (hg : ∀ i, DifferentiableAt ℂ (g i) v) :
    delta v k (fun x => ∑ i, g i x) = ∑ i, delta v k (g i) := by
  unfold delta direction
  rw [fderiv_fun_sum (u := univ) (fun i _ => hg i),_root_.sum_apply,Finset.mul_sum]

end SharpPeriods.Dlog
