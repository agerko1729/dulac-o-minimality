module

public import SharpLN.SharpStatement

@[expose] public section

/-!
# Changing the order of the coordinates

Definition 1.9 in Binyamini, Novikov and Zak prescribes
projection to the initial coordinates. A permutation, or
substitution of coordinates and constants, follows from
these axioms via copying with one sum of squares.
-/

namespace SharpLN.Model.SharpFiltration

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {A : Assignment} {E U : ℕ → ℕ} (h : SharpFiltration A E U)
variable {n k F G D C : ℕ} {X Y : Set (RealSpace n)}

include h

private theorem binary (hx : A n X F D) (hy : A n Y G C) :
    A n (X ∪ Y) (max F G) (D+C) ∧ A n (X ∩ Y) (max F G) (D+C) := by
  let S : Fin 2 → Set (RealSpace n) := ![X,Y]
  let f := ![F,G]
  let d := ![D,C]
  have ht : ∀ i, A n (S i) (f i) (d i) := by
    simpa [Fin.forall_fin_two,S,f,d] using And.intro hx hy
  obtain ⟨hu,hi⟩ := h.finite n 2 S f d (by omega) ht
  have he : (⋃ i, S i) = X ∪ Y := by ext; simp [S,Fin.exists_fin_two]
  have he' : (⋂ i, S i) = X ∩ Y := by ext; simp [S,Fin.forall_fin_two]
  have hf : Finset.univ.sup f ≤ max F G := by
    apply Finset.sup_le
    simp [f,Fin.forall_fin_two]
  have hd : (∑ i, d i) = D+C := by simp [d,Fin.sum_univ_two]
  rw [he,hd] at hu
  rw [he',hd] at hi
  exact ⟨h.monotone _ _ _ _ _ _ hu hf le_rfl,h.monotone _ _ _ _ _ _ hi hf le_rfl⟩

theorem closed (hx : Cost A n X F D) : A n X F D := by
  induction hx with
  | atom hx => exact hx
  | poly p => exact h.polynomial _ p
  | enlarge _ hf hd ih => exact h.monotone _ _ _ _ _ _ ih hf hd
  | compl _ ih => exact h.complement _ _ _ _ ih
  | project _ ih => exact h.projection _ _ _ _ ih
  | first _ ih => exact (h.cylinders _ _ _ _ ih).1
  | last _ ih => exact (h.cylinders _ _ _ _ ih).2
  | union _ _ ha hb => exact (binary h ha hb).1
  | inter _ _ ha hb => exact (binary h ha hb).2

theorem initial_coordinates (hx : A n X F D) (hk : k ≤ n) : A k (front hk '' X) F D :=
  h.closed (Formula.project_many hk X (Cost.atom hx))

theorem substitute (hx : A n X F D) (σ : Fin n → Formula.Arg k) :
    A k (Formula.args σ ⁻¹' X) (F+k) (D+2) :=
  h.closed (Formula.pullback (Cost.atom hx) (h.arity _ _ _ _ hx) σ)

theorem permute (hx : A n X F D) (σ : Equiv.Perm (Fin n)) :
    A n ((fun x => x ∘ σ) '' X) (F+n) (D+2) := by
  let τ : Fin n → Formula.Arg n := fun i => .inl (σ.symm i)
  have he : (fun x => x ∘ σ) '' X = Formula.args τ ⁻¹' X := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change (fun i => x (σ (σ.symm i))) ∈ X
      simpa only [Equiv.apply_symm_apply] using hx
    intro hy
    exact ⟨_,hy,funext fun i => congrArg y (σ.symm_apply_apply i)⟩
  rw [he]
  exact h.substitute hx τ

end

end SharpLN.Model.SharpFiltration
