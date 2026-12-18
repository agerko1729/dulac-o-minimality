module

public import SharpLN.SmoothSharpClosure

@[expose] public section

/-!
# Quantifying a block of arbitrary real coordinates

Reindex the free and bound variables separately. The resulting
degree exponent works for existential and universal quantification.
-/

namespace SharpLN.SmoothSA

open FiberDescent Set Function Ordinary

noncomputable section

set_option autoImplicit false

variable {σ τ : Type}

def existsBlock (S : Set (σ ⊕ τ → ℝ)) := {x | ∃ y, Sum.elim x y ∈ S}

def allBlock (S : Set (σ ⊕ τ → ℝ)) := {x | ∀ y, Sum.elim x y ∈ S}

def blockPower (a : ℕ → ℕ) (m n : ℕ) := (shift a (m+n))^[n] 1

theorem blockPower_primrec {a : ℕ → ℕ} (ha : Primrec a) : Primrec₂ (blockPower a) :=
  (Primrec.nat_iterate .snd (.const 1)
    ((shift_primrec ha).comp₂ ((Primrec.nat_add.comp .fst .snd).comp₂ .left) .right)).to₂

variable [Fintype σ] [Fintype τ]

private noncomputable def order := ((Fintype.equivFin σ).sumCongr (Fintype.equivFin τ)).trans finSumFinEquiv

private theorem order_left (i : σ) :
    order (τ := τ) (.inl i) = (Fintype.equivFin σ i).castAdd (Fintype.card τ) := rfl

theorem block_reindex {S : Set (σ ⊕ τ → ℝ)} {d D : ℕ} (hs : SignBudget id S d)
    (h : ∀ T : Set (Space (Fintype.card σ + Fintype.card τ)), SignBudget id T d →
      SignBudget id (head (Fintype.card σ) (Fintype.card τ) '' T) D) : SignBudget id (existsBlock S) D := by
  let m := Fintype.card σ
  let n := Fintype.card τ
  let e : σ ⊕ τ ≃ Fin (m+n) := order
  let f : Space (m+n) → σ ⊕ τ → ℝ := fun z => z ∘ e
  let g : (σ → ℝ) → Space m := fun x => x ∘ (Fintype.equivFin σ).symm
  have he' (i : σ) : e (.inl i) = (Fintype.equivFin σ i).castAdd n := order_left i
  have hf : SignBudget id (f ⁻¹' S) d :=
    budget_affine hs (fun i => MvPolynomial.X (e i)) (by simp) fun _ _ => MvPolynomial.eval_X _
  have hh := h _ hf
  have he : existsBlock S = g ⁻¹' (head m n '' (f ⁻¹' S)) := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      let z := Sum.elim x y ∘ e.symm
      have hz : f z = Sum.elim x y := by ext i; simp [f,z]
      refine ⟨z,show f z ∈ S from hz.symm ▸ hy,?_⟩
      ext i
      obtain ⟨u,rfl⟩ := (Fintype.equivFin σ).surjective i
      have h' := congrFun hz (.inl u)
      simpa [head,f,g,he'] using h'
    · rintro ⟨z,hz,h'⟩
      let y := f z ∘ Sum.inr
      have he : Sum.elim x y = f z := by
        funext i
        cases i with
        | inl i => simpa [g,head,f,he'] using (congrFun h' (Fintype.equivFin σ i)).symm
        | inr i => rfl
      exact ⟨y,he.symm ▸ (show f z ∈ S from hz)⟩
  rw [he]
  exact budget_affine hh (fun i => MvPolynomial.X ((Fintype.equivFin σ).symm i)) (by simp) fun _ _ =>
    MvPolynomial.eval_X _

variable {S : Set (σ ⊕ τ → ℝ)} {d : ℕ} {a : ℕ → ℕ}

theorem Eliminate.exists_sharp (h : Eliminate (sharp a)) (hs : SignBudget id S d) :
    SignBudget id (existsBlock S) ((d+2)^blockPower a (Fintype.card σ) (Fintype.card τ)) :=
  block_reindex hs fun _ hT => h.sharp_block _ le_rfl (budget_mono hT (show d ≤ (d+2)^1 by simp))

theorem Eliminate.all_sharp (h : Eliminate (sharp a)) (hs : SignBudget id S d) :
    SignBudget id (allBlock S) ((d+2)^blockPower a (Fintype.card σ) (Fintype.card τ)) := by
  have he : allBlock S = (existsBlock Sᶜ)ᶜ := by ext x; simp [allBlock,existsBlock]
  rw [he]
  exact complement_budget (h.exists_sharp (complement_budget hs))

end
end SharpLN.SmoothSA
