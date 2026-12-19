module

public import SharpLN.SmoothQuantifiers
public import SharpLN.SmoothTangent
import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

/-!
# Degree bounds for coordinate expressions

The bounds work for arbitrary coefficient values and for
coordinate blocks indexed by any finite type.
-/

namespace SharpLN.SmoothSA

open Set FiberDescent Ordinary MvPolynomial

noncomputable section

set_option autoImplicit false

variable {σ τ ι : Type} {d e : ℕ} {f g : (σ → ℝ) → ℝ}

def BExpr (d : ℕ) (f : (σ → ℝ) → ℝ) := ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ d ∧ ∀ x, eval x p = f x

def BExprs (d : ℕ) (F : (σ → ℝ) → τ → ℝ) := ∀ i, BExpr d (fun x => F x i)

theorem BExpr.mono (h : BExpr d f) (hd : d ≤ e) : BExpr e f :=
  Exists.imp (fun _ h' => ⟨h'.1.trans hd,h'.2⟩) h

theorem BExpr.var (i : σ) : BExpr 1 (fun x => x i) := ⟨X i,by simp,by simp⟩

theorem BExpr.const (t : ℝ) : BExpr d (fun _ : σ → ℝ => t) := ⟨C t,by simp,by simp⟩

theorem BExpr.sub (hf : BExpr d f) (hg : BExpr d g) : BExpr d (fun x => f x - g x) := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hg
  refine ⟨p-q,?_,by simp [hp',hq']⟩
  exact (totalDegree_sub _ _).trans (max_le hp hq)

theorem BExpr.mul (hf : BExpr d f) (hg : BExpr e g) : BExpr (d+e) (fun x => f x * g x) := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hg
  exact ⟨p*q,(totalDegree_mul _ _).trans (Nat.add_le_add hp hq),by simp [hp',hq']⟩

theorem BExpr.scale (t : ℝ) (h : BExpr d f) : BExpr d (fun x => t * f x) := by
  simpa only [zero_add] using (BExpr.const (d := 0) t).mul h

theorem BExpr.sq (h : BExpr d f) : BExpr (d+d) (fun x => f x ^ 2) := by simpa only [pow_two] using h.mul h

theorem BExpr.sum [Fintype ι] {F : ι → (σ → ℝ) → ℝ} (h : ∀ i, BExpr d (F i)) :
    BExpr d (fun x => ∑ i, F i x) := by
  choose p hp hp' using h
  exact ⟨∑ i, p i,totalDegree_finsetSum_le fun i _ => hp i,by simp [hp']⟩

theorem BExpr.subst {X : (σ → ℝ) → τ → ℝ} (p : MvPolynomial τ ℝ) (hp : p.totalDegree ≤ d)
    (h : BExprs 1 X) : BExpr d (fun y => eval (X y) p) := by
  choose g hd he using h
  refine ⟨p.eval₂ C g,(degree_affine p g hd).trans hp,fun y => ?_⟩
  have hu : (eval y).comp C = RingHom.id ℝ := by ext t; simp
  rw [eval_eval₂,hu,funext (fun i => he i y),eval₂_id]

theorem BExprs.budget {X : (σ → ℝ) → τ → ℝ} {S : Set (τ → ℝ)} (h : BExprs 1 X)
    (hs : SignBudget id S d) : SignBudget id (X ⁻¹' S) d := by
  choose g hd he using h
  exact budget_affine hs g hd fun y i => he i y

theorem BExprs.zero [Fintype τ] {X : (σ → ℝ) → τ → ℝ} (h : BExprs d X) :
    SignBudget id {x | X x = 0} (Fintype.card τ + d) := by
  choose g hd he using h
  simpa only [id_eq,he,funext_iff,Pi.zero_apply] using budget_zero (c := id) g hd

theorem BExpr.lt (hf : BExpr d f) (hg : BExpr d g) : SignBudget id {x | f x < g x} (1+d) := by
  obtain ⟨p,hp,he⟩ := hg.sub hf
  refine ⟨{p},by simp,?_,?_⟩
  · simpa using hp.trans (Nat.le_add_left d 1)
  · intro x y h
    simpa [he] using (h p (by simp)).1

theorem BExpr.le (hf : BExpr d f) (hg : BExpr d g) : SignBudget id {x | f x ≤ g x} (1+d) := by
  have he : {x | f x ≤ g x} = {x | g x < f x}ᶜ := by ext; simp
  rw [he]
  exact complement_budget (hg.lt hf)

variable {m D : ℕ}

theorem Patch.plane_cost (S : Patch m D) {x v : (σ → ℝ) → Space m} (hx : BExprs 1 x) (hv : BExprs d v) :
    SignBudget id {y | v y ∈ S.plane (x y)} (S.r+(D+d)) := by
  have h : BExprs (D+d) (fun y => fderiv ℝ (equations S.polys) (x y) (v y)) := by
    intro i
    simp only [deriv_equations,gradient_apply]
    exact BExpr.sum fun j =>
      (BExpr.subst _ ((PathPolynomial.partial_degree _ _).trans (S.degree i)) hx).mul (hv j)
  have hh := h.zero
  rw [Fintype.card_fin] at hh
  exact hh

end
end SharpLN.SmoothSA
