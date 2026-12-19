module

public import PeriodGeometry.Iteration
public import PeriodGeometry.Joint

@[expose] public section

/-!
# The holomorphic solution of a coordinate equation

The initial term may itself depend holomorphically on the
parameters. The Picard series is normally summable on compact
sets and solves the integral equation on the whole domain.
-/

noncomputable section

set_option autoImplicit false

open Set Metric Matrix MeasureTheory SharpLN.LN SharpPeriods.Exponential

namespace SharpPeriods.Horizontal

variable {n r : ℕ} {U : Set (Space n)} {j : Fin n}
  {A : Space n → Mat r} {V : Space n → Vector r}

def picard (j : Fin n) (A : Space n → Mat r) (V : Space n → Vector r) (x : Space n) (a : Fin r) :=
  ∑' k, terms j A V k x a

variable (hs : Stable j U) (hA : HolMat A U) (hV : HolVec V U)

include hs hA hV in
theorem hasSum_picard {x : Space n} (hx : x ∈ U) (a : Fin r) :
    HasSum (fun k => terms j A V k x a) (picard j A V x a) := by
  obtain ⟨b,hb,h⟩ := terms_bound hs hA hV isCompact_singleton (singleton_subset_iff.mpr hx)
  have he (k) : ‖terms j A V k x a‖ ≤ b k := by
    simpa only [Complex.ofReal_one,ray_one] using h k x rfl 1 ⟨zero_le_one,le_rfl⟩ a
  exact (hb.of_norm_bounded he).hasSum

include hs hA hV in
theorem picard_analytic (ho : IsOpen U) : HolVec (picard j A V) U := by
  intro a x hx
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have hu : PolyCauchy.box x R ⊆ U := by rwa [PolyCauchy.box_eq _ _ hR.le]
  have hk : IsCompact (PolyCauchy.box x R) := by
    rw [PolyCauchy.box_eq _ _ hR.le]
    exact isCompact_closedBall _ _
  obtain ⟨b,hb,hh⟩ := terms_bound hs hA hV hk hu
  have hf (k) : PolyCauchy.Separate x R (fun y => terms j A V k y a) := by
    have h := (terms_analytic hs hA hV k a).mono hu
    exact ⟨h.continuousOn,fun y hy i => (slice_deriv (h y hy).differentiableAt i).differentiableAt⟩
  refine PolyCauchy.analytic_tsum hR.le hf hb ?_ x (fun i => by simpa using hR)
  intro k y hy
  simpa only [Complex.ofReal_one,ray_one] using hh k y hy 1 ⟨zero_le_one,le_rfl⟩ a

include hs hA hV in
theorem picard_integral {x : Space n} (hx : x ∈ U) :
    picard j A V x = V x + integrate j A (picard j A V) x := by
  obtain ⟨b,hb,hh⟩ := terms_bound hs hA hV isCompact_singleton (singleton_subset_iff.mpr hx)
  obtain ⟨B,hB,h⟩ := line_bound hs hA isCompact_singleton (singleton_subset_iff.mpr hx)
  funext i
  let f (k : ℕ) (t : ℝ) := (lineMatrix j A x t *ᵥ terms j A V k (ray j x t)) i
  let g (t : ℝ) := (lineMatrix j A x t *ᵥ picard j A V (ray j x t)) i
  have hc (k) : ContinuousOn (f k) (Icc 0 1) := by
    have he := hs.path (hA.act (terms_analytic hs hA hV k) i) hx
    simp only [f,lineMatrix,smul_mulVec,Pi.smul_apply,smul_eq_mul]
    exact continuousOn_const.mul he
  have hn (k) (t) (ht : t ∈ Icc 0 1) : ‖f k t‖ ≤ r*B*b k :=
    action_le hB (h x rfl t ht) (hh k x rfl t ht) i
  have he (t) (ht : t ∈ Icc 0 1) : HasSum (fun k => f k t) (g t) :=
    sum_action _ (hasSum_picard hs hA hV (hs x hx t ht)) i
  have hi := sum_line hc (hb.mul_left (r*B)) hn he
  have hscale (X : Space n → Vector r) :
      (∫ t in 0..1, (lineMatrix j A x t *ᵥ X (ray j x t)) i) = integrate j A X x i := by
    rw [← integrate_scale,Complex.ofReal_one,ray_one]
  simp only [f,g,hscale] at hi
  have hsum : HasSum (fun k => terms j A V (k+1) x i) (integrate j A (picard j A V) x i) := hi
  have hh := (hasSum_picard hs hA hV hx i).summable.tsum_eq_zero_add
  rw [hsum.tsum_eq] at hh
  exact hh

include hs hA hV in
theorem picard_initial {x : Space n} (hx : x ∈ U) (h0 : x j = 0) : picard j A V x = V x := by
  rw [picard_integral hs hA hV hx]
  funext i
  simp only [Pi.add_apply,integrate,primitive_zero _ _ h0,add_zero]

end SharpPeriods.Horizontal