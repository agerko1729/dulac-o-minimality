module

public import SharpLN.SmoothClosure
import all SharpLN.SmoothClosure

@[expose] public section

/-!
# Polynomial degree growth for real projection and closure

When one-variable elimination has polynomial cost, eliminating
a whole block and taking the topological closure still have
polynomial cost with primitive-recursive exponents.
-/

namespace SharpLN.SmoothSA

open Set Function FiberDescent Ordinary AnnularRecursion

noncomputable section

set_option autoImplicit false

variable {m k d u M : ℕ} {a : ℕ → ℕ}

def sharp (a : ℕ → ℕ) (m d : ℕ) := (d+2)^a m

theorem sharp_primrec (h : Primrec a) : Primrec₂ (sharp a) := by
  have hp : Primrec₂ (fun i j : ℕ => i^j) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact (hp.comp (Primrec.nat_add.comp .snd (.const _)) (h.comp .fst)).to₂

def shift (a : ℕ → ℕ) (M u : ℕ) := (u+2) * runningMax a M

theorem shift_primrec (h : Primrec a) : Primrec₂ (shift a) :=
  (Primrec.nat_mul.comp (Primrec.nat_add.comp .snd (.const _)) ((runningMax_primrec h).comp .fst)).to₂

theorem Eliminate.shift (h : Eliminate (sharp a)) (hm : m ≤ M) {S : Set (Space (m+1))}
    (hs : SignBudget id S ((d+2)^u)) : SignBudget id (project S) ((d+2)^SmoothSA.shift a M u) := by
  refine budget_mono (h _ _ _ hs) ?_
  unfold sharp SmoothSA.shift
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (price_add d u) _).trans
    (Nat.pow_le_pow_right (by positivity) (le_runningMax a hm))

theorem Eliminate.sharp_block (h : Eliminate (sharp a)) (k : ℕ) (hm : m+k ≤ M)
    {S : Set (Space (m+k))} (hs : SignBudget id S ((d+2)^u)) :
    SignBudget id (head m k '' S) ((d+2)^((SmoothSA.shift a M)^[k] u)) := by
  induction k generalizing u with
  | zero =>
    change SignBudget id (id '' S) ((d+2)^u)
    simpa using hs
  | succ k ih =>
    have h' : SignBudget id (project (m := m+k) S) ((d+2)^SmoothSA.shift a M u) :=
      h.shift (by omega) hs
    rw [Function.iterate_succ_apply]
    have hh := ih (by omega) h'
    rw [project_eq, image_image] at hh
    exact hh

def closeExponent (a : ℕ → ℕ) (m : ℕ) :=
  shift a (2*m+1) ((shift a (2*m+1))^[m] (2*m+4) + 2)

theorem closeExponent_primrec (h : Primrec a) : Primrec (closeExponent a) := by
  have hb : Primrec (fun i : ℕ => 2*i) := Primrec.nat_mul.comp (.const _) .id
  have hm := Primrec.succ.comp hb
  have hs := shift_primrec h
  exact hs.comp hm (Primrec.nat_add.comp (Primrec.nat_iterate .id (Primrec.nat_add.comp hb (.const _))
    (hs.comp₂ (hm.comp₂ .left) .right)) (.const _))

theorem Eliminate.sharp_closure (h : Eliminate (sharp a)) {S : Set (Space m)} (hs : SignBudget id S d) :
    SignBudget id (_root_.closure S) ((d+2)^closeExponent a m) := by
  rw [closure_eq]
  have h₁ : d+2*m+3 ≤ (d+2)^(2*m+4) := by
    have hp : 2*m+3 ≤ (d+2)^(2*m+3) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
    rw [show 2*m+4 = (2*m+3)+1 by omega,pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right _ hp)
    nlinarith [Nat.zero_le (m*d)]
  let u := (SmoothSA.shift a (2*m+1))^[m] (2*m+4)
  have h₂ := h.sharp_block m (M := 2*m+1) (by omega) (budget_mono (tube_cost hs) h₁)
  have h₃ := budget_mono (budget_inter radius_cost (complement_budget h₂))
    (show 2+(d+2)^u ≤ (d+2)^(u+2) by rw [add_comm]; exact price_add d u)
  exact complement_budget (h.shift (by omega) h₃)

end
end SharpLN.SmoothSA
