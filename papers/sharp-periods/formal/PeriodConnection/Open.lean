module

public import PeriodConnection.Pivot
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-!
# The exceptional locus has empty interior

At the diagonal specialization the determinant is one.
Regular arrangements occur arbitrarily close to any real arrangement.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset Set


variable {σ : Type} [Fintype σ] {h : Input σ → ℝ} {k : ℕ}

theorem Param.analytic (hh : Param h k) : AnalyticOnNhd ℝ h Set.univ := by
  obtain ⟨p, _, he⟩ := hh
  rw [← funext he]
  exact AnalyticOnNhd.eval_mvPolynomial p

theorem Param.dense (hh : Param h k) (x : Input σ) (hx : h x ≠ 0) :
    Dense {z | h z ≠ 0} := by
  obtain ⟨p, _, hp⟩ := hh
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_contra! he
  have hz : p = 0 := by
    let box := fun i => Ioo (y i - ε) (y i + ε)
    refine MvPolynomial.funext_set box (fun i => Ioo_infinite (by linarith)) ?_
    intro z hz
    have hd : dist y z < ε := (dist_pi_lt_iff hε).mpr fun i => by
      obtain ⟨hl, hu⟩ := hz i (Set.mem_univ _)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    rw [hp, map_zero]
    exact not_not.mp (fun h' => hd.not_ge (he z h'))
  exact hx (by rw [← hp, hz, map_zero])

namespace Pivot

variable {m d q : ℕ} (T : Pivot m d q)

theorem discriminant_analytic : AnalyticOnNhd ℝ T.discriminant Set.univ := by
  have hf := (T.discriminant_degree id).analytic
  let g : Coeffs m d q →L[ℝ] Input (Slot m d q) :=
    ContinuousLinearMap.pi fun (i : Slot m d q) =>
      (ContinuousLinearMap.proj i.2 : (Power m d → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj i.1 : Coeffs m d q →L[ℝ] (Power m d → ℝ))
  have he (z : Coeffs m d q) :
      AnalyticAt ℝ ((fun x => T.discriminant (read id x)) ∘ g) z :=
    (hf _ (Set.mem_univ _)).comp (g.analyticAt z)
  exact fun z _ => he z

theorem open_regular : IsOpen T.regular :=
  isOpen_ne_fun T.discriminant_analytic.continuous continuous_const

theorem dense_regular : Dense T.regular := by
  have he := (T.discriminant_degree id).dense (flatten T.base) T.regular_base
  have hc : Continuous (read id : Input (Slot m d q) → Coeffs m d q) := by
    exact continuous_pi fun i => continuous_pi fun j => continuous_apply (i,j)
  intro z
  change read id (flatten z) ∈ closure T.regular
  refine closure_mono ?_ (mem_closure_image hc.continuousAt (he (flatten z)))
  rintro _ ⟨u, hu, rfl⟩
  exact hu

end Pivot

end SharpPeriods.Connection
