module

public import PeriodLogic.Coefficients

@[expose] public section

/-!
# Bounded-degree evaluation and formal partial derivatives
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset SharpPeriods.Connection MvPolynomial

variable {m n s b d : ℕ}

theorem expand (p : CPoly m) (hp : p.totalDegree ≤ s) (z : Space m) :
    eval z p = ∑ e : Power m s, p.coeff e * ∏ i : Fin m, z i ^ e.val i := by
  conv_lhs => rw [← reconstruct hp, polynomial,map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [eval_monomial,e.val.prod_fintype _ (fun _ => pow_zero _)]

private theorem diff_degree (i : Fin m) (p : CPoly m) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  apply Finset.sup_le
  intro s hs
  have hc := mem_support_iff.mp hs
  rw [coeff_pderiv] at hc
  have ht := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hc))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at ht
  exact (Nat.le_add_right _ _).trans ht

namespace PolyTerm

variable {p : RealSpace n → CPoly m} {z : RealSpace n → Space m}

theorem eval (hp : PolyTerm b s d p) (hz : ∀ i, Term b d (fun x => z x i))
    (h : Room b s) (hm : m ≤ s) :
    Term b (d+7) (fun x => MvPolynomial.eval (z x) (p x)) := by
  have hy (e : Power m s) : Term b (d+4) (fun x => ∏ i, z x i ^ e.val i) :=
    Term.prod h.eight (h.fin' hm) fun i => (hz i).pow h.eight (h.index (exponent_le e i))
  have hv (e : Power m s) : Term b (d+5) (fun x => (p x).coeff e * ∏ i, z x i ^ e.val i) :=
    ((hp.coeff e).up (by omega)).mul (hy e) h.eight
  exact (Term.sum h.eight (h.powers hm) hv).congr fun x => (expand (p x) (hp.degree x) (z x)).symm

theorem diff (hp : PolyTerm b s d p) (h : Room b s) (i : Fin m) :
    PolyTerm b s (d+1) (fun x => pderiv i (p x)) := by
  refine ⟨fun x => (diff_degree ..).trans (hp.degree x),fun e => ?_⟩
  have hk : e.val i+1+1 ≤ b := by have := exponent_le e i; have := h.size; omega
  refine ((hp.allCoeff h.two (e.val+Finsupp.single i 1)).mul
    (Term.nat (e.val i+1) hk h.two) h.eight).congr fun x => ?_
  rw [coeff_pderiv,Nat.cast_add,Nat.cast_one]

theorem integral (p : CPoly m) (h : Room b s) (hd : p.totalDegree ≤ s)
    (hi : ∀ e, ∃ z : ℤ, p.coeff e = (z : ℂ) ∧ z.natAbs ≤ s) :
    PolyTerm b s d (fun _ : RealSpace n => p) := by
  refine ⟨fun _ => hd,fun e => ?_⟩
  obtain ⟨z,hz,hs⟩ := hi e.val
  rw [hz]
  exact Term.int z (h.index hs) h.two

end PolyTerm

end SharpPeriods.Logic
