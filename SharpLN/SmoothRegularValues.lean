module

public import SharpLN.SmoothCritical

@[expose] public section

/-!
# Regular polynomial cutting levels

The critical locus is a semialgebraic set. On every
smooth subpiece of it the polynomial has finite image.
This leaves all but finitely many regular levels.
-/

namespace SharpLN.SmoothSA.Patch

open Set Function Filter Ordinary
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {m d : ℕ} (P : Patch m d) (p : Pol m) {a : ℕ → ℕ}

def critical := {x | x ∈ P.source ∧ ∀ v ∈ P.plane x, gradient p x v = 0}

theorem critical_sa (hq : QE) : SA (· ∈ P.critical p) := by
  have h : SA (· ∈ P.source) := ⟨_,P.cost⟩
  refine h.and (hq.all ((P.plane_sa exprs_left exprs_right).imp ?_))
  have h' : Expr (fun y : Fin m ⊕ Fin m → ℝ => gradient p (left y) (right y)) := by
    simp only [gradient_apply]
    exact Expr.sum fun j => (Expr.subst _ exprs_left).mul (exprs_right j)
  exact h'.eq (Expr.const 0)

theorem critical_finite (ha : SmoothCover a) (hq : QE) :
    ((fun x => MvPolynomial.eval x p) '' P.critical p).Finite := by
  obtain ⟨D,n,c,hc⟩ := (P.critical_sa p hq).patches ha
  rw [hc,image_iUnion]
  refine finite_iUnion fun i => (c i).finite_image (fun x _ => (polynomial_deriv p x).differentiableAt)
    fun x hx v hv => ?_
  have hs : (c i).source ⊆ P.critical p := hc.symm ▸ subset_iUnion (fun j => (c j).source) i
  rw [(polynomial_deriv p x).fderiv]
  exact (hs hx).2 v ((c i).plane_mono P (fun _ hy => (hs hy).1) hx hv)

def Regular (t : ℝ) : Prop := ∀ x ∈ P.source, MvPolynomial.eval x p = t → ∃ v ∈ P.plane x, gradient p x v = 1

theorem regular_cofinite (ha : SmoothCover a) (hq : QE) : ∀ᶠ t in cofinite, P.Regular p t := by
  filter_upwards [(P.critical_finite p ha hq).compl_mem_cofinite] with t ht x hx he
  have h : ¬∀ v ∈ P.plane x, gradient p x v = 0 := fun hn => ht ⟨x,⟨hx,hn⟩,he⟩
  push Not at h
  obtain ⟨v,hv,hv'⟩ := h
  exact ⟨_,(P.plane x).smul_mem (gradient p x v)⁻¹ hv,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv']⟩

end
end SharpLN.SmoothSA.Patch
