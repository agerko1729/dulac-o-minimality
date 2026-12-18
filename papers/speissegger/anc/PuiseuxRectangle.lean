module
public import FixedQuestion
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

open Question
namespace Rectangle

def scale (d : Plane) : Plane →L[ℝ] Plane :=
  (d.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (d.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)

def center (a b : Plane) : Plane := ((a.1+b.1)/2,(a.2+b.2)/2)
def radius (a b : Plane) : Plane := ((b.1-a.1)/2,(b.2-a.2)/2)
def backscale (a b : Plane) : Plane →L[ℝ] Plane := scale ( (radius a b).1⁻¹, (radius a b).2⁻¹)
def lift (a b z : Plane) := center a b + scale (radius a b) z
def lower (a b z : Plane) := backscale a b (z - center a b)

variable {a b : Plane}

def Good (a b : Plane) : Prop := a.1 < b.1 ∧ a.2 < b.2

theorem Good.r₁ (h : Good a b) : 0 < (radius a b).1 := half_pos (sub_pos.mpr h.1)
theorem Good.r₂ (h : Good a b) : 0 < (radius a b).2 := half_pos (sub_pos.mpr h.2)

theorem Good.left (h : Good a b) (z : Plane) : scale (radius a b) (backscale a b z) = z := by
  apply Prod.ext
  · exact mul_inv_cancel_left₀ h.r₁.ne' z.1
  · exact mul_inv_cancel_left₀ h.r₂.ne' z.2

theorem Good.right (h : Good a b) (z : Plane) : backscale a b (scale (radius a b) z) = z := by
  apply Prod.ext
  · exact inv_mul_cancel_left₀ h.r₁.ne' z.1
  · exact inv_mul_cancel_left₀ h.r₂.ne' z.2

theorem Good.lift_lower (h : Good a b) (z : Plane) : lift a b (lower a b z) = z := by
  rw [lift,lower,h.left,add_sub_cancel]

theorem Good.lower_lift (h : Good a b) (z : Plane) : lower a b (lift a b z) = z := by
  rw [lower,lift,add_sub_cancel_left,h.right]

theorem Good.closed (h : Good a b) {z : Plane} (hz : z ∈ Metric.closedBall 0 1) :
    lift a b z ∈ Icc a.1 b.1 ×ˢ Icc a.2 b.2 := by
  rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_le,abs_le] at hz
  have hf (r s x : ℝ) (h : r < s) (hp : -1 ≤ x ∧ x ≤ 1) :
      (r+s)/2 + (s-r)/2*x ∈ Icc r s := by
    constructor <;> nlinarith [hp.1,hp.2]
  exact ⟨hf _ _ _ h.1 hz.1,hf _ _ _ h.2 hz.2⟩

theorem Good.inside (h : Good a b) {z : Plane} (hz : lift a b z ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2) :
    z ∈ Metric.ball 0 1 := by
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_lt,abs_lt]
  have hf (r s x : ℝ) (h : r < s) (hp : (r+s)/2 + (s-r)/2*x ∈ Ioo r s) :
      -1 < x ∧ x < 1 := by
    constructor <;> nlinarith [hp.1,hp.2]
  exact ⟨hf _ _ _ h.1 hz.1,hf _ _ _ h.2 hz.2⟩

theorem lift_analytic (z : Plane) : AnalyticAt ℝ (lift a b) z :=
  analyticAt_const.add ((scale _).analyticAt z)

/-- Squaring the first component removes the choice of time orientation
while retaining the analytic field across its zero locus. -/
def field (a b : Plane) (V : Plane → Plane) (z : Plane) : Plane :=
  let p := V (lift a b z)
  backscale a b (p.1 • p)

theorem Good.analytic (h : Good a b) {V : Plane → Plane}
    (hV : AnalyticOnNhd ℝ V (Icc a.1 b.1 ×ˢ Icc a.2 b.2)) :
    AnalyticOnNhd ℝ (field a b V) (Metric.closedBall 0 1) := by
  intro z hz
  have ht := (hV _ (h.closed hz)).comp (lift_analytic z)
  exact ((backscale a b).analyticAt _).comp ((analyticAt_fst.comp ht).smul ht)

end Rectangle

end Speissegger.Puiseux
