module

public import SharpLN.SmoothPredicates

@[expose] public section

/-!
# Auxiliary variable blocks

Polynomial coordinate expressions can be combined into a
single vector of free variables before a quantifier is applied.
-/

namespace SharpLN.SmoothSA

open MvPolynomial Function

noncomputable section

set_option autoImplicit false

variable {σ τ υ ι : Type}

def Exprs (u : (σ → ℝ) → τ → ℝ) := ∀ i, Expr (fun x => u x i)

def left (x : σ ⊕ τ → ℝ) := x ∘ Sum.inl

def right (x : σ ⊕ τ → ℝ) := x ∘ Sum.inr

theorem exprs_left : Exprs (left (σ := σ) (τ := τ)) := fun i => Expr.var (Sum.inl i : σ ⊕ τ)

theorem exprs_right : Exprs (right (σ := σ) (τ := τ)) := fun i => Expr.var (Sum.inr i : σ ⊕ τ)

theorem Exprs.combine {u : (σ → ℝ) → τ → ℝ} {v : (σ → ℝ) → υ → ℝ} (hu : Exprs u) (hv : Exprs v) :
    Exprs (fun x => Sum.elim (u x) (v x)) := by
  rintro (i | i)
  · exact hu i
  · exact hv i

theorem Expr.comp {g : (τ → ℝ) → ℝ} {u : (σ → ℝ) → τ → ℝ} (hg : Expr g) (hu : Exprs u) :
    Expr (fun x => g (u x)) := by
  obtain ⟨p,hp⟩ := hg
  simpa [hp] using Expr.subst p hu

theorem Exprs.comp {v : (τ → ℝ) → υ → ℝ} {u : (σ → ℝ) → τ → ℝ} (hv : Exprs v) (hu : Exprs u) :
    Exprs (fun x => v (u x)) := fun i => (hv i).comp hu

theorem Expr.sum [Fintype ι] {u : ι → (σ → ℝ) → ℝ} (h : ∀ i, Expr (u i)) :
    Expr (fun x => ∑ i, u i x) := by
  choose p hp using h
  exact ⟨∑ i, p i,fun _ => by simp [hp]⟩

theorem Expr.leAbs {f g : (σ → ℝ) → ℝ} (hf : Expr f) (hg : Expr g) : SA (fun x => f x ≤ |g x|) := by
  have h := (hf.le hg).or (hf.le ((Expr.const 0).sub hg))
  exact h.congr fun _ => by simp [le_abs]

variable [Fintype σ] [Fintype τ] (h : QE) {p : (σ → ℝ) → (τ → ℝ) → Prop}

include h

theorem QE.ex (hp : SA (fun z => p (left z) (right z))) : SA (fun x => ∃ y, p x y) := h _ _ _ hp

theorem QE.all (hp : SA (fun z => p (left z) (right z))) : SA (fun x => ∀ y, p x y) := by
  simpa using (h.ex (p := fun x y => ¬p x y) hp.not).not

theorem QE.realEx {p : (σ → ℝ) → ℝ → Prop} (hp : SA (fun z : σ ⊕ Unit → ℝ => p (left z) (right z ()))) :
    SA (fun x => ∃ y, p x y) := by
  refine (h.ex (p := fun x (y : Unit → ℝ) => p x (y ())) hp).congr fun x => ?_
  exact ⟨fun ⟨y,hy⟩ => ⟨_,hy⟩,fun ⟨y,hy⟩ => ⟨fun _ => y,hy⟩⟩

theorem QE.realAll {p : (σ → ℝ) → ℝ → Prop} (hp : SA (fun z : σ ⊕ Unit → ℝ => p (left z) (right z ()))) :
    SA (fun x => ∀ y, p x y) := by
  simpa using (h.realEx (p := fun x y => ¬p x y) hp.not).not

end
end SharpLN.SmoothSA
