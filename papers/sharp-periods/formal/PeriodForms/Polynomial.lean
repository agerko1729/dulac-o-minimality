module

public import PeriodForms.Charts
public import PeriodCycles.Density

@[expose] public section

/-!
# Polynomial chart numerators and common denominators
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Forms

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles SharpPeriods.Stokes Set Volumes

variable {a k n m d l : ℕ}

theorem rep_smooth {f : RealSpace k → ℝ} (h : Rep f d) : ContDiff ℝ 1 f := by
  obtain ⟨p,hd,he⟩ := h
  rw [← funext he]
  clear he hd
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : RealSpace k => c))
  | add p q hp hq => simpa only [MvPolynomial.eval_add] using hp.add hq
  | mul_X p i hp => simpa only [MvPolynomial.eval_mul,MvPolynomial.eval_X] using hp.mul (contDiff_apply ℝ (fun _ => ℝ) i)

theorem rep_copy {f : RealSpace k → ℝ} {g : RealSpace l → RealSpace k} (h : Rep f d)
    (hg : Copy g) : Rep (fun x => f (g x)) d := by
  obtain ⟨p,hp,he⟩ := h
  simpa only [he] using Rep.evaluate hg p hp

theorem smooth_append (t : RealSpace a) : ContDiff ℝ 1 (fun y : RealSpace m => Fin.append t y) := by
  apply contDiff_pi.mpr
  refine Fin.addCases ?_ ?_
  · intro i
    simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : RealSpace m => t i))
  · intro i
    simpa using (contDiff_apply ℝ (fun _ => ℝ) i : ContDiff ℝ 1 (fun y : RealSpace m => y i))

namespace Charts

variable {A : Charts k n m}

structure Bounded (A : Charts k n m) (d : ℕ) : Prop where
  den : ∀ i, Rep (A.den i) d
  smooth : ∀ i, ContDiff ℝ 1 (A.num i)
  coord : ∀ (i : Fin A.count) (v : Fin n → RealSpace m) (L : ℂ →L[ℝ] ℝ),
    Rep (fun x => L (A.num i x v)) d

theorem Bounded.regular (h : A.Bounded d) : A.Smooth :=
  ⟨fun i => rep_smooth (h.den i),h.smooth⟩

theorem Smooth.fiber {B : Charts (a+m) n m} (h : B.Smooth) (t : RealSpace a) : (B.fiber t).Smooth :=
  ⟨fun i => (h.den i).comp (smooth_append t),fun i => (h.num i).comp (smooth_append t)⟩

theorem Bounded.square (h : A.Bounded d) : Rep A.sq (2*d) :=
  Rep.sum (fun i => (h.den i).power 2)

def weightedCoeff (A : Charts k n m) (v : Fin n → RealSpace m) (L : ℂ →L[ℝ] ℝ)
    (x : RealSpace k) := ∑ i, A.den i x * L (A.num i x v)

theorem Bounded.weight (h : A.Bounded d) (v : Fin n → RealSpace m) (L : ℂ →L[ℝ] ℝ) :
    Rep (A.weightedCoeff v L) (2*d) := by
  rw [two_mul]
  exact Rep.sum (fun i => (h.den i).mul (h.coord i v L))

theorem blended_apply (v : Fin n → RealSpace m) (L : ℂ →L[ℝ] ℝ) (x : RealSpace k) :
    L (A.blended x v) = A.weightedCoeff v L x / A.sq x := by
  simp only [blended,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.sum_apply,
    map_smul,map_sum,smul_eq_mul,div_eq_inv_mul,weightedCoeff]

end Charts

end SharpPeriods.Forms
