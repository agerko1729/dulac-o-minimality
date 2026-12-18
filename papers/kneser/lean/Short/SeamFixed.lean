import Short.SeamContinuous
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Interval

noncomputable section
namespace Short.Kneser.Seam
open Complex Set Filter MeasureTheory
open scoped Topology Interval
set_option autoImplicit false

open scoped NNReal

abbrev Edge (L : ℂ) := Icc (-L.im) L.im
abbrev Data (L : ℂ) := C(Edge L, ℂ)

variable {L : ℂ} (pt : IsUpperFixed L)

def extendLine (g : Data L) (z : ℂ) := g (projIcc _ _ (edge_le pt) z.im)

theorem extend_cont (g : Data L) : Continuous (extendLine pt g) :=
  g.continuous.comp (continuous_projIcc.comp continuous_im)

theorem extend_eq (g : Data L) (y : Edge L) :
    extendLine pt g (u L y) = g y := by
  rw [extendLine, u_im, projIcc_val]

def act (g : Data L) : Data L :=
  ⟨fun y => 1 + extOp L (extendLine pt g) y,
    continuous_const.add (extOp_cont pt (extend_cont pt g)).domRestrict⟩

theorem act_dist (g f : Data L) :
    dist (act pt g) (act pt f) ≤ rate L * dist g f := by
  let G := extendLine pt g
  let F := extendLine pt f
  have hg : Continuous G := extend_cont pt g
  have hf : Continuous F := extend_cont pt f
  have hh (t : ℝ) (ht : t ∈ Icc (-L.im) L.im) : ‖(G-F) (u L t)‖ ≤ dist g f := by
    change ‖g _ - f _‖ ≤ _
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist _
  let H := fun t => ‖extOp L G t - extOp L F t‖
  have hi : ∀ t ∈ Ioo (-L.im) L.im, H t ≤ rate L * dist g f := by
    intro t ht
    simp only [H,extOp,ite_eq_left ht]
    rw [← op_sub (g:=G) (f:=F) pt ht (hg.comp (u_cont L)).continuousOn
      (hf.comp (u_cont L)).continuousOn]
    exact op_le pt ht hh
  have he : closure (Ioo (-L.im) L.im) = Icc (-L.im) L.im :=
    closure_Ioo (by linarith [pt.pos])
  have hc : ContinuousOn H (closure (Ioo (-L.im) L.im)) := by
    rw [he]
    exact ((extOp_cont pt hg).sub (extOp_cont pt hf)).norm
  apply (ContinuousMap.dist_le (mul_nonneg (rate_pos pt).le dist_nonneg)).mpr
  intro y
  change dist (1 + extOp L G y) (1 + extOp L F y) ≤ _
  rw [dist_add_left, dist_eq_norm]
  exact le_on_closure (g:=fun _ => rate L * dist g f) hi hc continuousOn_const
    (he.symm ▸ y.2)

theorem act_contracts : ContractingWith (⟨rate L, (rate_pos pt).le⟩ : ℝ≥0) (act pt) :=
  ⟨rate_lt_one pt, LipschitzWith.of_dist_le_mul (act_dist pt)⟩

/-- At either end the fixed-point equation becomes multiplication
by a complex number with strictly positive real part. -/
theorem endpoint_pos {m v : ℂ} (hm : m.re < 1) (he : v = 1 + v*m) :
    0 < v.re := by
  have hr : 0 < (1-m).re := by simpa using hm
  have hn : 1-m ≠ 0 := fun h => by rw [h, zero_re] at hr; exact lt_irrefl _ hr
  have he' : v = (1-m)⁻¹ := by
    rw [← one_div, eq_div_iff hn]
    linear_combination he
  rw [he', inv_re]
  exact div_pos hr (Complex.normSq_pos.mpr hn)

theorem exists_density (pt : IsUpperFixed L) :
    ∃ g : ℂ → ℂ, ContinuousOn (fun t => g (u L t)) (Icc (-L.im) L.im) ∧
      (∀ t ∈ Ioo (-L.im) L.im, g (u L t) = 1 + op L g (u L t)) ∧
      0 < (g L).re ∧ 0 < (g (star L)).re := by
  let f := ContractingWith.fixedPoint (act pt) (act_contracts pt)
  have hf : act pt f = f := (act_contracts pt).fixedPoint_isFixedPt
  let g := extendLine pt f
  have he (t : ℝ) (ht : t ∈ Icc (-L.im) L.im) :
      g (u L t) = 1 + extOp L g t := by
    calc
      _ = f ⟨t,ht⟩ := extend_eq pt f ⟨t,ht⟩
      _ = act pt f ⟨t,ht⟩ := by rw [hf]
      _ = _ := rfl
  have hp (t : ℝ) (ht : t ∈ Icc (-L.im) L.im) (hi : t ∉ Ioo (-L.im) L.im) :
      0 < (g (u L t)).re := by
    have hm : (mass L t).re < 1 := by
      rw [mass_re pt ht]
      linarith [div_pos pt.pos Real.pi_pos]
    apply endpoint_pos hm
    simpa only [extOp,ite_eq_right hi] using he t ht
  refine ⟨g, ((extend_cont pt f).comp (u_cont L)).continuousOn, ?_,?_,?_⟩
  · intro t ht
    simpa only [extOp,ite_eq_left ht] using he t ⟨ht.1.le,ht.2.le⟩
  · exact hp L.im ⟨edge_le pt,le_rfl⟩ (by simp)
  · exact hp (-L.im) ⟨le_rfl,edge_le pt⟩ (by simp)


end Short.Kneser.Seam
