module

public import PeriodGeometry.MatrixDeriv
public import PeriodGeometry.Picard

@[expose] public section

/-!
# Existence and uniqueness with data on a coordinate hyperplane

Successive integration solves the differential equation. For a
zero initial value the same factorial estimates apply to a
constant sequence, forcing the solution to vanish.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix MeasureTheory SharpLN.LN SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Horizontal

variable {n r : ℕ} {U : Set (Space n)} {j : Fin n} {A : Space n → Mat r}
  {X Y : Space n → Vector r}

theorem solve_axis (ho : IsOpen U) (hs : Stable j U) (hA : HolMat A U) (hY : HolVec Y U) :
    ∃ X, HolVec X U ∧ Equation U j A X ∧ ∀ x ∈ U, x j = 0 → X x = Y x := by
  let V := fun x => Y (ray j x 0)
  have hV := hY.reset hs
  let X := picard j A V
  have hX : HolVec X U := picard_analytic hs hA hV ho
  have hg : HolVec (integrate j A X) U := fun a => primitive_analytic hs (hA.act hX a)
  refine ⟨X,hX,fun x hx => ?_,fun x hx h0 => ?_⟩
  · have he : EqOn X (fun y => V y + integrate j A X y) U :=
      fun _ hy => picard_integral hs hA hV hy
    rw [dv_congr ho he hx, dv_add hV hg hx, dv_reset hY hs hx, zero_add]
    exact funext fun a => direction_primitive hs (hA.act hX a) hx
  · have he : ray j x 0 = x := by
      unfold ray
      rw [zero_mul,← h0,Function.update_eq_self]
    exact (picard_initial hs hA hV hx h0).trans (congrArg Y he)

theorem primitive_congr (hs : Stable j U) {f g : Space n → ℂ} (he : EqOn f g U)
    {x : Space n} (hx : x ∈ U) : primitive j f x = primitive j g x := by
  unfold primitive lineMean
  refine congrArg (x j * ·) (intervalIntegral.integral_congr fun t ht => ?_)
  exact he (hs x hx t (by simpa using ht))

theorem Equation.integral (he : Equation U j A X) (hs : Stable j U) (hX : HolVec X U)
    {x : Space n} (hx : x ∈ U) :
    integrate j A X x = X x - X (ray j x 0) := by
  funext i
  have h : EqOn (fun y => (A y *ᵥ X y) i) (direction j (fun y => X y i)) U :=
    fun _ hy => congrFun (he _ hy).symm i
  exact (primitive_congr hs h hx).trans (primitive_direction hs (hX i) hx)

/-- Uniqueness is local to a single segment and requires no
coefficient bounds as input. -/
theorem Equation.zero (he : Equation U j A X) (hs : Stable j U) (hA : HolMat A U) (hX : HolVec X U)
    {x : Space n} (hx : x ∈ U) (h₀ : X (ray j x 0) = 0) : X x = 0 := by
  obtain ⟨B,hB,ha⟩ := line_bound hs hA isCompact_singleton (singleton_subset_iff.mpr hx)
  obtain ⟨V,_,hv⟩ := vector_bound hs hX isCompact_singleton (singleton_subset_iff.mpr hx)
  let W := fun (_ : ℕ) (t : ℝ) => X (ray j x t)
  have hi (k t) (ht : t ∈ Icc (0 : ℝ) 1) (a : Fin r) :
      W (k+1) t a = ∫ u in 0..t, (lineMatrix j A x u *ᵥ W k u) a := by
    have h := he.integral hs hX (hs x hx t ht)
    rw [ray_ray,zero_mul,h₀,sub_zero] at h
    exact (congrFun h.symm a).trans (integrate_scale X x a t)
  have h := successive_bound (X := W) hB (ha x rfl) (hv x rfl) hi
  funext i
  have hb (k) : ‖X x i‖ ≤ weight (r*B) V k := by
    simpa [W] using h k 1 ⟨zero_le_one,le_rfl⟩ i
  have hz := ge_of_tendsto (summable_weight (r*B) V).tendsto_atTop_zero (Filter.Eventually.of_forall hb)
  exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))

theorem Equation.unique (he : Equation U j A X) (he' : Equation U j A Y)
    (hs : Stable j U) (hA : HolMat A U) (hX : HolVec X U) (hY : HolVec Y U)
    {x : Space n} (hx : x ∈ U) (h₀ : X (ray j x 0) = Y (ray j x 0)) : X x = Y x := by
  exact sub_eq_zero.mp ((he.sub he' hX hY).zero hs hA (hX.sub hY) hx (sub_eq_zero.mpr h₀))

end SharpPeriods.Horizontal