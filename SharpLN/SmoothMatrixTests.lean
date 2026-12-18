module

public import SharpLN.SmoothMatrixExpr
public import SharpLN.SmoothColorPartition

@[expose] public section

/-!
# Testing the matrix along all tangents

Only one block projection is needed. The existential
variables describe both the matrix and one tangent
vector violating the proposed conclusion.
-/

namespace SharpLN.SmoothSA

open Set Function FiberDescent Ordinary

noncomputable section

set_option autoImplicit false

variable {m q d D N : ℕ} {a : ℕ → ℕ}

def matrixPower (a : ℕ → ℕ) (m q : ℕ) := (3*m+2*q+15)*blockPower a m (q*m+m)+2

theorem matrixPower_primrec (h : Primrec a) : Primrec₂ (matrixPower a) := by
  have hl : Primrec₂ (fun m q : ℕ => 3*m+2*q+15) :=
    Primrec.nat_add.comp₂ (Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂ (.const _) .left)
      (Primrec.nat_mul.comp₂ (.const _) .right)) (.const _)
  exact Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂ hl ((blockPower_primrec h).comp₂ .left
    (Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂ .right .left) .left))) (.const _)

private theorem matrix_price (m q D : ℕ) :
    D+(m+(D+1))+(m+q+5) ≤ (D+2)^(3*m+2*q+13) := by
  have hp : 3*m+2*q+12 ≤ (D+2)^(3*m+2*q+12) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  rw [show 3*m+2*q+13 = (3*m+2*q+12)+1 by omega,pow_succ]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hp)
  nlinarith [Nat.zero_le (m*D),Nat.zero_le (q*D)]

def tangentTest (B : E m → E m →L[ℝ] E q) (R : (E m →L[ℝ] E q) → Space m → Prop) : Color m Prop :=
  fun x T => ∀ v ∈ T, R (B (point x)) v

theorem Eliminate.tangent_cost (h : Eliminate (sharp a)) {K : Set (E m)} {B : E m → E m →L[ℝ] E q}
    (hg : SignBudget matrixCoords {u | u.1 ∈ K ∧ u.2 = B u.1} d) (hd : d ≤ D)
    (P : Patch m D) (hr : P.r ≤ m) (hs : P.source ⊆ point ⁻¹' K)
    {R : (E m →L[ℝ] E q) → Space m → Prop}
    (hR : SignBudget id {u | R (matrixVar u) (directionVar u)} N) (hN : N ≤ m+q+5) :
    SignBudget id {x | x ∈ P.source ∧ tangentTest B R x (P.plane x)} ((D+2)^matrixPower a m q) := by
  let Y := {u : Vars m q → ℝ | ((point (baseVar u) ∈ K ∧ matrixVar u = B (point (baseVar u))) ∧
    directionVar u ∈ P.plane (baseVar u)) ∧ ¬ R (matrixVar u) (directionVar u)}
  have hY : SignBudget id Y (d+(P.r+(D+1))+N) :=
    budget_inter (budget_inter (graph_cost hg) (P.plane_cost baseExpr directionExpr)) (complement_budget hR)
  have h₁ : d+(P.r+(D+1))+N ≤ (D+2)^(3*m+2*q+13) :=
    le_trans (by omega) (matrix_price m q D)
  have h₂ := h.exists_sharp (budget_mono hY h₁)
  simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_prod,Entries] at h₂
  have he : {x | x ∈ P.source ∧ tangentTest B R x (P.plane x)} = P.source ∩ (existsBlock Y)ᶜ := by
    ext x
    constructor
    · rintro ⟨hx,ht⟩
      refine ⟨hx,?_⟩
      rintro ⟨u,⟨⟨_,hu⟩,hv⟩,hh⟩
      exact hh (hu.symm ▸ ht _ hv)
    · rintro ⟨hx,ht⟩
      refine ⟨hx,fun v hv => ?_⟩
      by_contra hn
      apply ht
      let A := B (point x)
      let z := Sum.elim (entries A) v
      have he' : matrixVar (Sum.elim x z) = A := array_entries A
      exact ⟨z,⟨⟨hs hx,he'⟩,hv⟩,he'.symm ▸ hn⟩
  rw [he]
  have h₃ := budget_mono h₂ (price_comp _ _ _)
  let t := (3*m+2*q+15)*blockPower a m (q*m+m)
  have h₄ : SignBudget id (P.source ∩ (existsBlock Y)ᶜ) (D+(D+2)^t) :=
    budget_inter P.cost (complement_budget h₃)
  refine budget_mono h₄ ?_
  change _ ≤ (D+2)^(t+2)
  have hh := price_sum D 1 t
  rw [pow_one,show 1+t+1=t+2 by omega] at hh
  omega

theorem nondegenerate_cost : SignBudget id
    {u : Vars m q → ℝ | matrixVar u (point (directionVar u)) = 0 → directionVar u = 0} (m+q+5) := by
  let A := {u : Vars m q → ℝ | coords (matrixVar u (point (directionVar u))) = 0}
  let T := {u : Vars m q → ℝ | directionVar u = 0}
  have hA : SignBudget id A (q+2) := by
    simpa only [Fintype.card_fin] using (matrixExpr (m := m) (q := q)).zero
  have hT : SignBudget id T (m+1) := by
    simpa only [Fintype.card_fin] using (directionExpr (m := m) (q := q)).zero
  have he : {u : Vars m q → ℝ | matrixVar u (point (directionVar u)) = 0 → directionVar u = 0} = Aᶜ ∪ T := by
    ext u
    have hu (v : E q) : coords v = 0 ↔ v = 0 := (EuclideanSpace.equiv (Fin q) ℝ).map_eq_zero_iff
    simp only [A,T,mem_ofPred_eq,mem_union,mem_compl_iff,hu,imp_iff_not_or]
  rw [he]
  exact budget_mono (union_budget (complement_budget hA) hT) (by omega)

end
end SharpLN.SmoothSA
