module

public import SharpLN.ContactRows

@[expose] public section

/-!
# Polynomial tests for rows with coordinate denominators

The degree added by clearing the denominators is at
most the number of parameter directions.
-/

namespace SharpLN.Presentation

open LN Set SmoothSA Function

set_option autoImplicit false

noncomputable section

variable {σ : Type} {m d k : ℕ}

theorem polynomial_smooth {f : RealSpace m → ℝ} (h : BExpr d f) : ContDiff ℝ 1 f := by
  obtain ⟨p,_,he⟩ := h
  rw [← funext he]
  exact (smooth_polynomial p).of_le (by simp)

theorem polynomial_preimage {f : RealSpace m → ℝ} (h : BExpr d f)
    {X : (σ → ℝ) → RealSpace m} (hx : BExprs 1 X) : BExpr d (f ∘ X) := by
  obtain ⟨p,hp,he⟩ := h
  rw [← funext he]
  exact BExpr.subst p hp hx

private theorem product_cost {f : Fin k → (σ → ℝ) → ℝ} (h : ∀ i, BExpr 1 (f i)) (I : Finset (Fin k)) :
    BExpr k (fun z => ∏ i ∈ I, f i z) := by
  have hh (s : Finset (Fin k)) : BExpr s.card (fun z => ∏ i ∈ s, f i z) := by
    induction s using Finset.induction_on with
    | empty => simpa using (BExpr.const (σ := σ) (d := 0) 1)
    | insert i s hi ih => simpa [hi,add_comm] using (h i).mul ih
  exact (hh I).mono ((Finset.card_le_univ I).trans_eq (Fintype.card_fin _))

structure RationalRow (m k d : ℕ) where
  pivot : Fin m
  src : Fin k → Fin m
  num : Fin k → RealSpace m → ℝ
  den : Fin k → RealSpace m → ℝ
  top : ∀ i, BExpr d (num i)
  bottom : ∀ i, BExpr 1 (den i)

namespace RationalRow

variable (q : RationalRow m k d)

def map (x : RealSpace m) : RealSpace m →L[ℝ] ℝ :=
  ContinuousLinearMap.proj q.pivot - ∑ i, (q.num i x / q.den i x) • ContinuousLinearMap.proj (q.src i)

theorem map_apply (x v : RealSpace m) :
    q.map x v = v q.pivot - ∑ i, (q.num i x / q.den i x)*v (q.src i) := by
  simp [map,smul_eq_mul]

def cleared (x v : RealSpace m) :=
  (∏ i, q.den i x)*v q.pivot - ∑ i, (∏ j ∈ Finset.univ.erase i, q.den j x)*q.num i x*v (q.src i)

theorem budget {X V : (σ → ℝ) → RealSpace m} (hx : BExprs 1 X) (hv : BExprs 1 V) :
    BExpr (k+d+1) (fun z => q.cleared (X z) (V z)) := by
  have h (I : Finset (Fin k)) : BExpr k (fun z => ∏ i ∈ I, q.den i (X z)) :=
    product_cost (fun i => polynomial_preimage (q.bottom i) hx) I
  refine (((h Finset.univ).mul (hv q.pivot)).mono (by omega)).sub (BExpr.sum (fun i => ?_))
  exact ((h _).mul (polynomial_preimage (q.top i) hx)).mul (hv (q.src i))

theorem ker {x : RealSpace m} (h : ∀ i, q.den i x ≠ 0) (v : RealSpace m) :
    q.map x v = 0 ↔ q.cleared x v = 0 := by
  let c := ∏ i, q.den i x
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => h i)
  have he : c * q.map x v = q.cleared x v := by
    rw [map_apply,mul_sub,Finset.mul_sum]
    unfold cleared
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : c = (∏ j ∈ Finset.univ.erase i, q.den j x)*q.den i x :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    rw [hi]
    field_simp [h i]
  rw [← he,mul_eq_zero]
  simp only [hc,false_or]

theorem smooth {x : RealSpace m} (h : ∀ i, q.den i x ≠ 0) : ContDiffAt ℝ 1 q.map x := by
  refine contDiffAt_const.sub (ContDiffAt.sum (fun i _ => ?_))
  exact ((polynomial_smooth (q.top i)).contDiffAt.div
    (polynomial_smooth (q.bottom i)).contDiffAt (h i)).smul contDiffAt_const

end RationalRow

end

end SharpLN.Presentation
