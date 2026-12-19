module

public import PeriodLogic.Evaluation

@[expose] public section

/-!
# Matrix operations with polynomial sign graphs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset Matrix

variable {n m s b d : ℕ} {A : RealSpace n → Matrix (Fin m) (Fin m) ℂ}

theorem Term.det (h : Room b s) (hm : m ≤ s) (ha : ∀ i j, Term b d (fun x => A x i j)) :
    Term b (d+4) (fun x => (A x).det) := by
  simp_rw [Matrix.det_apply]
  apply Term.sum h.eight (h.perms hm)
  intro σ
  have ht : Term b (d+2) (fun x => ∏ i, A x (σ i) i) :=
    Term.prod h.eight (h.fin' hm) fun i => ha (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using ht
  · simpa [hs] using ht.neg

theorem Term.adjugate (h : Room b s) (hm : m ≤ s) (ha : ∀ i j, Term b d (fun x => A x i j))
    (i j : Fin m) : Term b (d+4) (fun x => (A x).adjugate i j) := by
  simp_rw [Matrix.adjugate_apply]
  apply Term.det h hm
  intro u v
  by_cases hu : u = j
  · subst u
    simp only [Matrix.updateRow_self]
    by_cases hv : v = i
    · subst v
      simp only [Pi.single_eq_same]
      exact Term.one h.two
    · simp only [Pi.single_eq_of_ne hv]
      exact Term.zero h.two
  · simpa only [Matrix.updateRow_ne hu] using ha u v

theorem Term.inverse (h : Room b s) (hm : m ≤ s) (ha : ∀ i j, Term b d (fun x => A x i j))
    (i j : Fin m) : Term b (d+5) (fun x => (A x)⁻¹ i j) := by
  refine ((Term.adjugate h hm ha i j).div (Term.det h hm ha) h.eight).congr fun x => ?_
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,div_eq_inv_mul]

theorem Term.matrixMul {k l : ℕ} {P : RealSpace n → Matrix (Fin k) (Fin m) ℂ}
    {Q : RealSpace n → Matrix (Fin m) (Fin l) ℂ} (h : Room b s) (hm : m ≤ s)
    (hp : ∀ i j, Term b d (fun x => P x i j)) (hq : ∀ i j, Term b d (fun x => Q x i j))
    (i : Fin k) (j : Fin l) : Term b (d+3) (fun x => (P x * Q x) i j) :=
  Term.sum h.eight (h.fin' hm) fun t => (hp i t).mul (hq t j) h.eight

theorem Term.matrixOne (h : Room b s) (i j : Fin m) :
    Term b d (fun _ : RealSpace n => (1 : Matrix (Fin m) (Fin m) ℂ) i j) := by
  rw [Matrix.one_apply]
  split
  · exact Term.one h.two
  · exact Term.zero h.two

end SharpPeriods.Logic
