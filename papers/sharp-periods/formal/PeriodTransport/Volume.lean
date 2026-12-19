module

public import PeriodTransport.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differential of the actual weighted volume
-/

namespace SharpPeriods.Transport

open Set MeasureTheory MvPolynomial Connection Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The weighted volume as a polynomial moment

Admissibility makes the roof positive everywhere that all of the
other labels are positive. The numerator is their product.
-/

section Volume

variable {m d l : ℕ}

def volumePoly (s : Volumes.Arrangement m d l) : Poly m :=
  ∏ i : Fin (l+1), poly s i.castSucc

theorem volumePoly_degree (s : Volumes.Arrangement m d l) :
    (volumePoly s).totalDegree ≤ (l+1)*d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i : Fin (l+1) => fun _ => poly_degree s i.castSucc)

theorem region_admissible {s : Volumes.Arrangement m d l} (hs : s ∈ Volumes.admissible m d l) :
    region s = Volumes.active (Volumes.labels s) := by
  ext x
  constructor
  · exact fun hx => ⟨hx.1,fun i => hx.2 i.castSucc⟩
  intro hx
  have hp : 0 < Volumes.product (Volumes.labels s) x := Finset.prod_pos fun i _ => hx.2 i
  have hq := hp.trans (hs.1 x (Volumes.ball_subset_closed m hx.1))
  exact ⟨hx.1,Fin.lastCases hq (fun i => hx.2 i)⟩

theorem sqrt_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a / Real.sqrt (a*b) = Real.sqrt (a/b) := by
  rw [Real.sqrt_mul ha.le,Real.sqrt_div ha.le]
  have h₁ := (Real.sqrt_pos.mpr ha).ne'
  have h₂ := (Real.sqrt_pos.mpr hb).ne'
  field_simp
  exact (Real.sq_sqrt ha.le).symm

theorem volume_moment {s : Volumes.Arrangement m d l} (hs : s ∈ Volumes.admissible m d l) :
    Volumes.approximation s = pmoment s (volumePoly s) := by
  rw [pmoment_eq (admissible_boundary hs),region_admissible hs]
  apply setIntegral_congr_fun (Volumes.active_measurable (fun i => (ev_smooth (poly s i.castSucc)).continuous))
  intro x hx
  have hp : 0 < Volumes.product (Volumes.labels s) x := Finset.prod_pos fun i _ => hx.2 i
  have hq := hp.trans (hs.1 x (Volumes.ball_subset_closed m hx.1))
  unfold quotient volumePoly
  rw [map_prod,Fin.prod_univ_castSucc (fun i => eval x (poly s i))]
  exact (sqrt_ratio hp hq).symm

end Volume

/-!
## Differential of the actual weighted volume
-/

section Varying

variable {m d l : ℕ}

def volumeNumerator (m d l : ℕ) :=
  test (fun i : Fin (l+1) => labels m d (l+2) i.castSucc) Finset.univ

theorem volumeNumerator_smooth (m d l : ℕ) : ContDiff ℝ 1 (volumeNumerator m d l) :=
  test_smooth (fun _ => labels_smooth _) Finset.univ

theorem volumeNumerator_slice (s : Volumes.Arrangement m d l) :
    slice (volumeNumerator m d l) s = ev (volumePoly s) := by
  ext x
  simp [slice,volumeNumerator,volumePoly,test,ev,labels]

def volumeDerivative (s : Volumes.Arrangement m d l) (b : Fin m → Poly m) (c : Fin (l+2) → Poly m) :=
  volumePoly s * ((∑ i : Fin (l+1), c i.castSucc) + drift b c)

theorem volume_transport {s v : Volumes.Arrangement m d l} {b : Fin m → Poly m}
    {c : Fin (l+2) → Poly m} (hL : Equations (poly s) (poly v) b c) :
    transport (evs b) (evs c) (slice (volumeNumerator m d l) s) (source (volumeNumerator m d l) s v) =
      ev (volumeDerivative s b c) := by
  funext x
  let w := fun k => evs b k x
  let P := labels m d (l+2)
  let F := volumeNumerator m d l
  have hh i : fderiv ℝ (P i) (s,x) (v,w) = evs c i x * P i (s,x) := by
    rw [split_derivative (labels_smooth i)]
    exact (hL.translate Set.univ).eqn x (Set.mem_univ _) i
  have hg : fderiv ℝ F (s,x) (v,w) = F (s,x) * ∑ i : Fin (l+1), evs c i.castSucc x :=
    test_derivative (fun i : Fin (l+1) => (labels_smooth i.castSucc).differentiable one_ne_zero (s,x))
      (fun i => hh i.castSucc) Finset.univ
  change source F s v x + act (evs b) (slice F s) x + slice F s x * _ = _
  have he : source F s v x + act (evs b) (slice F s) x = fderiv ℝ F (s,x) (v,w) :=
    (split_derivative (volumeNumerator_smooth m d l) s v x w).symm
  rw [he,hg,← drift_eq]
  change slice F s x * _ + slice F s x * _ = _
  rw [volumeNumerator_slice]
  simp [evs,ev,volumeDerivative,mul_add]

theorem approximation_derivative {U : Set (Volumes.Arrangement m d l)}
    (hU : IsOpen U) (hu : PolyUnits U) {s : Volumes.Arrangement m d l} (hs : s ∈ U)
    (ha : s ∈ Volumes.admissible m d l) :
    DifferentiableAt ℝ Volumes.approximation s ∧
      ∀ v b c, Equations (poly s) (poly v) b c →
        fderiv ℝ Volumes.approximation s v = pmoment s (volumeDerivative s b c) := by
  have h := varying_derivative hU hu hs (admissible_boundary ha) (volumeNumerator_smooth m d l)
  have he : Volumes.approximation =ᶠ[𝓝 s]
      period (Volumes.closedTwo m) (labels m d (l+2)) (volumeNumerator m d l) := by
    filter_upwards [(Volumes.admissible_open m d l).mem_nhds ha] with t ht
    rw [volume_moment ht,period,volumeNumerator_slice]
    rfl
  refine ⟨h.1.congr_of_eventuallyEq he,fun v b c hL => ?_⟩
  rw [he.fderiv_eq,h.2 v b c hL,volume_transport hL]
  rfl

end Varying

end
end SharpPeriods.Transport
