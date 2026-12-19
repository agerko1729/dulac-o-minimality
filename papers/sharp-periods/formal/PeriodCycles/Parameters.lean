module

public import PeriodCycles.On
public import PeriodCycles.Combination

@[expose] public section

/-!
# Parameter-polynomial integrals on semialgebraic simplices

Only the slot dependence is polynomial. Different fibers
can have different semialgebraic descriptions, of unbounded
complexity. On a common conull subset differentiation in
the simplex variables preserves the polynomial degree.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Volumes Boxes Filter
open scoped Topology

namespace Polynomial

variable {a n m d e : ℕ} {W : Set (RealSpace a)}
  {g : RealSpace a → RealSpace n → RealSpace m}

theorem derivative
    (hp : ∀ x ∈ simplex n, ∀ j, On W (fun t => g t x j) d)
    (hg : ∀ t ∈ W, ∃ h, Signs (mapGraph (simplex n) (g t)) h) :
    ∀ᵐ x ∂volume.restrict (simplex n), ∀ v j, On W (fun t => fderiv ℝ (g t) x v j) d := by
  obtain ⟨I⟩ := interpolation W d
  have hdiff : ∀ᵐ x ∂volume, ∀ i : I.Index, x ∈ simplex n → DifferentiableAt ℝ (g (I.node i)) x := by
    refine ae_all_iff.mpr fun i => ?_
    obtain ⟨h,hh⟩ := hg _ (I.node i).property
    exact (analytic_ae hh).mono (fun _ hx hs => (hx hs).differentiableAt (by simp))
  rw [← Measure.restrict_congr_set (interior_simplex_ae n)]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,ae_restrict_of_ae hdiff] with x hx hD
  intro v j
  refine I.reconstruct (fun i => fderiv ℝ (g (I.node i)) x v j) (fun t ht => ?_)
  have he : g t =ᶠ[𝓝 x] (fun y => ∑ i, I.weight i t • g (I.node i) y) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with z hz
    ext k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact I.expand (hp z hz k) t ht
  have h : HasFDerivAt (fun y => ∑ i, I.weight i t • g (I.node i) y)
      (∑ i, I.weight i t • fderiv ℝ (g (I.node i)) x) x :=
    HasFDerivAt.fun_sum (fun i _ => (hD i (interior_subset hx)).hasFDerivAt.const_smul (I.weight i t))
  rw [(h.congr_of_eventuallyEq he).fderiv]
  simp only [sum_apply,smul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

/-- The parameters enter the simplex map and the form
coefficients evaluated on it with separate degrees. -/
structure Chart (W : Set (RealSpace a)) (n m d e : ℕ) where
  sigma : RealSpace a → RealSpace n → RealSpace m
  omega : RealSpace a → RealSpace m → Form n m ℂ
  semialgebraic : ∀ t ∈ W, ∃ h, Signs (mapGraph (simplex n) (sigma t)) h
  continuous : ∀ t ∈ W, ContinuousOn (sigma t) (simplex n)
  regular : ∀ t ∈ W, ContinuousOn (omega t) (sigma t '' simplex n)
  mapDegree : ∀ x ∈ simplex n, ∀ j, On W (fun t => sigma t x j) d
  formDegree : ∀ x ∈ simplex n, ∀ (J : Fin n → Fin m) s,
    On W (fun t => coord s (omega t (sigma t x) (frame m ∘ J))) e

namespace Chart

variable (S : Chart W n m d e)

def value (t : RealSpace a) := simplexIntegral (S.sigma t) (S.omega t)

theorem integrable {t : RealSpace a} (ht : t ∈ W) :
    IntegrableOn (density (S.sigma t) (S.omega t)) (simplex n) := by
  obtain ⟨h,hh⟩ := S.semialgebraic t ht
  exact simplex_integrable hh (S.continuous t ht) (S.regular t ht)

theorem density_degree (s : Fin 2) :
    ∀ᵐ x ∂volume.restrict (simplex n), On W (fun t => coord s (density (S.sigma t) (S.omega t) x))
      (n*d+e) := by
  filter_upwards [ae_restrict_mem (compact_simplex n).measurableSet,
    derivative S.mapDegree S.semialgebraic] with x hx hD
  simp only [density_eq,map_smul,map_sum,smul_eq_mul]
  apply On.scale
  apply On.sum
  intro I
  apply On.mul _ (S.formDegree x hx I s)
  simp only [minor_eq]
  apply On.determinant
  exact fun i j => hD (frame n i) (I j)

theorem degree (s : Fin 2) : On W (fun t => coord s (S.value t)) (n*d+e) := by
  have h := integral (fun t ht => (coord s).integrable_comp (S.integrable ht)) (S.density_degree s)
  exact h.congr (fun _ ht => (coord s).integral_comp_comm (S.integrable ht))

end Chart

end Polynomial

end SharpPeriods.Cycles
