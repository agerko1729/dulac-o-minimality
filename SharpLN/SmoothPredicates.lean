module

public import SharpLN.SmoothQuantifiers
import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

/-!
# Qualitative semialgebraic predicates

A witness here is a finite sign budget. This interface is
used for statements that require no cost for the intermediate
sets, such as selecting a single approaching arc.
-/

namespace SharpLN.SmoothSA

open FiberDescent Set Ordinary MvPolynomial

noncomputable section

set_option autoImplicit false

variable {σ τ ι : Type}

def Expr (f : (σ → ℝ) → ℝ) := ∃ p : MvPolynomial σ ℝ, ∀ x, eval x p = f x

def SA (p : (σ → ℝ) → Prop) := ∃ d, SignBudget id {x | p x} d

def QE : Prop := ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (p : (σ ⊕ τ → ℝ) → Prop),
  SA p → SA (fun x => ∃ y, p (Sum.elim x y))

theorem Eliminate.qe {e : ℕ → ℕ → ℕ} (he : Eliminate e) : QE := by
  rintro σ τ _ _ p ⟨d,hd⟩
  let n := Fintype.card σ + Fintype.card τ + d
  refine ⟨(SmoothSA.advance e)^[Fintype.card τ] n,block_reindex hd ?_⟩
  exact fun _ h => he.block _ (budget_mono h (by unfold n; omega)) (by unfold n; omega)

variable {f g : (σ → ℝ) → ℝ} {p q : (σ → ℝ) → Prop}

theorem Expr.var (i : σ) : Expr (fun x => x i) := ⟨X i,fun _ => eval_X _⟩

theorem Expr.const (r : ℝ) : Expr (fun _ : σ → ℝ => r) := ⟨C r,fun _ => eval_C _⟩

theorem Expr.add (h : Expr f) (h' : Expr g) : Expr (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p+q,fun _ => by simp [hp,hq]⟩

theorem Expr.sub (h : Expr f) (h' : Expr g) : Expr (fun x => f x - g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p-q,fun _ => by simp [hp,hq]⟩

theorem Expr.mul (h : Expr f) (h' : Expr g) : Expr (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p*q,fun _ => by simp [hp,hq]⟩

theorem Expr.pow (h : Expr f) (n : ℕ) : Expr (fun x => f x ^ n) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p^n,fun _ => by simp [hp]⟩

theorem Expr.subst (p : MvPolynomial τ ℝ) {f : (σ → ℝ) → τ → ℝ} (h : ∀ i, Expr (fun x => f x i)) :
    Expr (fun x => eval (f x) p) := by
  choose P hP using h
  refine ⟨p.eval₂ C P, fun x => ?_⟩
  have he : (eval x).comp C = RingHom.id ℝ := by ext r; simp
  rw [eval_eval₂,he,eval₂_id,funext (fun i => hP i x)]

theorem SA.congr (h : SA p) (he : ∀ x, p x ↔ q x) : SA q := by
  have hh : p = q := funext fun x => propext (he x)
  exact hh ▸ h

theorem SA.not (h : SA p) : SA (fun x => ¬ p x) := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,complement_budget hd⟩

theorem SA.and (h : SA p) (h' : SA q) : SA (fun x => p x ∧ q x) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := h'
  exact ⟨d+e,budget_inter hd he⟩

theorem SA.or (h : SA p) (h' : SA q) : SA (fun x => p x ∨ q x) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := h'
  exact ⟨d+e,union_budget hd he⟩

theorem SA.imp (h : SA p) (h' : SA q) : SA (fun x => p x → q x) :=
  (h.not.or h').congr fun _ => by tauto

theorem SA.const (p : Prop) : SA (fun _ : σ → ℝ => p) := ⟨0, ∅, by simp,by simp,fun _ _ _ => Iff.rfl⟩

theorem SA.all [Fintype ι] {p : ι → (σ → ℝ) → Prop} (h : ∀ i, SA (p i)) :
    SA (fun x => ∀ i, p i x) := by
  classical
  have ht (s : Finset ι) : SA (fun x => ∀ i ∈ s, p i x) := by
    induction s using Finset.induction_on with
    | empty => simpa using (SA.const (σ := σ) True)
    | @insert i s _ ih => simpa using (h i).and ih
  simpa using ht Finset.univ

theorem SA.some [Fintype ι] {p : ι → (σ → ℝ) → Prop} (h : ∀ i, SA (p i)) :
    SA (fun x => ∃ i, p i x) := by
  simpa using (SA.all (fun i => (h i).not)).not

theorem Expr.pos (hf : Expr f) : SA (fun x => 0 < f x) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨_,budget_tests (c := id) (fun _ : Unit => p) (fun _ => le_rfl) (fun x y h => ?_)⟩
  simpa [hp] using (h ()).1

theorem Expr.lt (hf : Expr f) (hg : Expr g) : SA (fun x => f x < g x) := by
  simpa using (hg.sub hf).pos

theorem Expr.le (hf : Expr f) (hg : Expr g) : SA (fun x => f x ≤ g x) := by
  simpa using (hg.lt hf).not

theorem Expr.eq (hf : Expr f) (hg : Expr g) : SA (fun x => f x = g x) :=
  ((hf.le hg).and (hg.le hf)).congr fun _ => le_antisymm_iff.symm

theorem SA.subst {p : (τ → ℝ) → Prop} (hp : SA p) {f : (σ → ℝ) → τ → ℝ}
    (h : ∀ i, Expr (fun x => f x i)) : SA (fun x => p (f x)) := by
  classical
  obtain ⟨d,s,_,_,hs⟩ := hp
  choose g hg using fun t : s => Expr.subst t.val h
  let D := Finset.univ.sup fun i => (g i).totalDegree
  have hd (i : s) : (g i).totalDegree ≤ D := Finset.le_sup (f := fun i => (g i).totalDegree) (Finset.mem_univ i)
  refine ⟨_,budget_tests (c := id) g hd (fun x y hxy => hs _ _ fun t ht => ?_)⟩
  simpa [hg] using hxy ⟨t,ht⟩

end
end SharpLN.SmoothSA
