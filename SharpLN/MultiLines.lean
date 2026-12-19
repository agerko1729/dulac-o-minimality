module

public import SharpLN.RayGeneric
public import SharpLN.RayBoundary
import all SharpLN.RayGeneric
import all SharpLN.RayBoundary

@[expose] public section

/-!
# Avoiding singular parameters along real lines

A normalized complex kernel vector replaces one column
of the perturbation matrix. Its spare complex entry
stores the real line parameter. A proper real hyperplane
therefore parametrizes all bad lines of any given slope.
-/

namespace SharpLN.Annular.Multiplicity

open Set Function Filter Ray MeasureTheory
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : V ι → V ι} {K : Set (V ι)}

def roots (F : V ι → V ι) (K : Set (V ι)) (p : Param ι) := {x ∈ K | shift F p x = 0}

def Regular (F : V ι → V ι) (K : Set (V ι)) (p : Param ι) : Prop :=
  ∀ x ∈ roots F K p, Injective (fderiv ℂ (shift F p) x)

private def slide (F : V ι → V ι) (j : ι) (v q : Param ι) :=
  Ray.bad F j j q + (Pi.single j (q.2 j j),0) - (q.2 j j).re • v

private theorem slide_diff (j : ι) (v q : Param ι) (hf : ContDiffAt ℂ 2 F q.1) :
    DifferentiableAt ℝ (slide F j v) q := by
  have h : DifferentiableAt ℝ (fun p : Param ι => (Pi.single j (p.2 j j) : V ι)) q := by
    apply differentiableAt_pi.mpr
    intro i
    by_cases he : i = j <;> simp [he]
    fun_prop
  have h' := Ray.bad_diff j j hf
  unfold slide
  fun_prop

theorem regular_lines (hf : ∀ x ∈ K, ContDiffAt ℂ 2 F x) (v : Param ι) :
    Dense {p | ∀ t : ℝ, Regular F K (p + t • v)} := by
  let C (j : ι) := {q : Param ι | q.1 ∈ K ∧ q ∈ Ray.plane j}
  have hh (j : ι) : ∀ᵐ p : Param ι ∂Measure.addHaar, p ∉ slide F j v '' C j := by
    have hn : Measure.addHaar (C j) = 0 := measure_mono_null (fun _ h => h.2) (Ray.plane_null j)
    have hd : DifferentiableOn ℝ (slide F j v) (C j) :=
      fun q hq => (slide_diff j v q (hf _ hq.1)).differentiableWithinAt
    have := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar hd hn
    simpa only [ae_iff,not_not,ofPred_mem_eq] using this
  apply Measure.dense_of_ae (μ := Measure.addHaar)
  filter_upwards [eventually_all.mpr hh] with p hp t x hx
  let z := p+t • v
  change Injective (fderiv ℂ (shift F z) x)
  rw [(shift_deriv z ((hf _ hx.1).differentiableAt (by norm_num))).fderiv]
  by_contra hn
  obtain ⟨j,w,hw,he⟩ := pivot _ hn
  let q : Param ι := (x,update z.2 j (update w j (t : ℂ)))
  have hq : q ∈ C j := ⟨hx.1,by simp [q,Ray.plane]⟩
  have hs : Ray.solve F j q = z.2 := Ray.solve_eq j x z.2 w t hw he
  have he' : F x + lin z.2 x = z.1 := sub_eq_zero.mp hx.2
  have hb : Ray.bad F j j q + (Pi.single j (q.2 j j),0) = z := by
    unfold Ray.bad
    rw [hs]
    exact Prod.ext ((sub_add_cancel _ _).trans he') (add_zero _)
  apply hp j
  refine ⟨q,hq,?_⟩
  rw [slide,hb,show (q.2 j j).re = t by simp [q]]
  exact add_sub_cancel_right _ _

omit [DecidableEq ι] in
theorem regular_targets (hf : ∀ x ∈ K, DifferentiableAt ℂ F x) :
    ∀ᵐ y : V ι ∂Measure.addHaar, Regular F K (y,0) := by
  filter_upwards [Ray.ae_regular F] with y hy x hx
  have h := hf x hx.1
  have he : F x = y := by simpa [shift,sub_eq_zero] using hx.2
  have hi := hy x (h.restrictScalars ℝ) he
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv] at hi
  rw [(shift_deriv _ h).fderiv,lin_zero,add_zero]
  exact hi

end
end SharpLN.Annular.Multiplicity
