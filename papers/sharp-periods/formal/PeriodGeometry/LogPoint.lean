module

public import PeriodGeometry.Matrices
public import PeriodGeometry.Shift

@[expose] public section

/-!
# Lifting a real sector into the logarithmic cover

Use the chosen continuous logarithms, including their angular
centers, and leave ordinary coordinates unchanged. The sector
factors invert the right action of the regularizing gauge.
-/

noncomputable section

set_option autoImplicit false

open Set SharpLN.LN SharpPeriods.Exponential

namespace SharpPeriods.Boxes.Angles

open Cover

variable {n s q r : ℕ} (A : Angles n s q)

def logPoint (x : RealSpace (n+n)) (j : Fin n) :=
  if h : j.val < s then A.sectorLog x ⟨j.val,h⟩ else A.point (liftReal x) j

theorem logPoint_radial (x : RealSpace (n+n)) (i : Fin s) :
    A.logPoint x (A.radial i) = A.sectorLog x i := by
  simp [logPoint, radial, i.isLt]

theorem proj_logPoint {x : RealSpace (n+n)} (hx : x ∈ realBox (n+n) s) :
    proj s (A.logPoint x) = A.point (liftReal x) := by
  funext j
  by_cases h : j.val < s
  · simp only [proj, logPoint, h, ↓reduceIte, ↓reduceDIte]
    exact A.exp_sectorLog hx ⟨j.val,h⟩
  · simp only [proj, logPoint, h, ↓reduceIte, ↓reduceDIte]

theorem real_mem {x : RealSpace (n+n)} (hx : x ∈ realBox (n+n) s) :
    A.point (liftReal x) ∈ polydisc n 8 := by
  apply A.point_mem
  intro i
  have h := hx i
  rw [liftReal, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  split at h <;> constructor <;> linarith [h.1, h.2]

theorem logPoint_mem {x : RealSpace (n+n)} (hx : x ∈ realBox (n+n) s) :
    A.logPoint x ∈ domain n s 16 := by
  rw [domain, mem_preimage, A.proj_logPoint hx]
  exact fun i => (A.real_mem hx i).trans (by norm_num)

theorem factors_eq {M : Fin s → Mat r} (hm : Commuting M) (t : ℕ)
    {x : RealSpace (n+n)} (hx : x ∈ realBox (n+n) s) :
    A.factors t M x = flow A.axes (shifted t M) (-A.logPoint x) := by
  rw [flow_factors _ _ (hm.shifted t), factors]
  have he : A.undo t M x =
      fun i => NormedSpace.exp ((-A.logPoint x) (Fin.castLE A.axes i) • shifted t M i) := by
    funext i
    change _ = NormedSpace.exp ((-A.logPoint x (A.radial i)) • shifted t M i)
    rw [logPoint_radial, shifted, undo_shift, A.exp_sectorLog hx]
    rfl
  rw [he]

end SharpPeriods.Boxes.Angles
