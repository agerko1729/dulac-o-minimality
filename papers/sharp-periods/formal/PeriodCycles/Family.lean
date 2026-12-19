module

public import PeriodCycles.Integrand
public import PeriodCycles.Simplex
public import PeriodCycles.Smooth
public import PeriodVolumes.Rates
public import PeriodDomains.Linear
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Integrals on a family of semialgebraic simplices

A chart is needed only on the image of the simplex. The
hypotheses concern the original map and the coefficients
of the form. The derivative, absolute convergence and the
integrand formula follow from these hypotheses.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Boxes Volumes Filter
open scoped ContDiff

variable {k n m D H A : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Family (U : Set (RealSpace k)) (n m D : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  map : RealSpace (k+n) → RealSpace m
  form : RealSpace (k+m) → Form n m E
  graph : Signs (mapGraph (box U (simplex n)) map) D
  continuous : ∀ t ∈ U, ContinuousOn (Jet.slice map t) (simplex n)
  coefficients : ∀ t ∈ U, ContinuousOn (fun y => form (Fin.append t y)) (Jet.slice map t '' simplex n)

namespace Family

variable {U : Set (RealSpace k)} (S : Family U n m D E)

def sigma (t : RealSpace k) := Jet.slice S.map t

def omega (t : RealSpace k) (y : RealSpace m) := S.form (Fin.append t y)

def value (t : RealSpace k) := simplexIntegral (S.sigma t) (S.omega t)

def Coefficients (L : E →L[ℝ] ℝ) (H : ℕ) : Prop :=
  ∃ W, Signs (mapGraph W (Cycles.coefficients S.form L)) H ∧
    ∀ t x, t ∈ U → x ∈ simplex n → Fin.append t (S.sigma t x) ∈ W

theorem analytic {t : RealSpace k} (ht : t ∈ U) :
    ∀ᵐ x ∂volume, x ∈ simplex n → ContDiffAt ℝ ω (S.sigma t) x :=
  analytic_ae (Tests.specialize S.graph ht)

theorem integrable {t : RealSpace k} (ht : t ∈ U) :
    IntegrableOn (density (S.sigma t) (S.omega t)) (simplex n) :=
  simplex_integrable (Tests.specialize S.graph ht) (S.continuous t ht) (S.coefficients t ht)

def extended (t : RealSpace k) := Jet.slice ((box U (simplex n)).indicator S.map) t

theorem extended_agrees {t : RealSpace k} (ht : t ∈ U) : EqOn (S.extended t) (S.sigma t) (simplex n) :=
  fun _ hx => indicator_of_mem (mem_box.mpr ⟨ht,hx⟩) _

theorem extended_integrable {t : RealSpace k} (ht : t ∈ U) :
    IntegrableOn (density (S.extended t) (S.omega t)) (simplex n) := by
  have he := S.extended_agrees ht
  have hg : mapGraph (simplex n) (S.extended t) = mapGraph (simplex n) (S.sigma t) := by
    ext z
    exact and_congr_right fun h => by rw [he h]
  apply simplex_integrable (d := D)
  · rw [hg]
    exact Tests.specialize S.graph ht
  · exact (S.continuous t ht).congr he
  · rw [he.image_eq]
    exact S.coefficients t ht

def source (U : Set (RealSpace k)) (n : ℕ) (t : RealSpace k) := {x | Fin.append t x ∈ box U (simplex n)}

def scalar (L : E →L[ℝ] ℝ) := component (box U (simplex n)) S.map S.form L

theorem source_eq {t : RealSpace k} (ht : t ∈ U) : source U n t = simplex n := by
  ext; simp [source,ht]

theorem scalar_integrable (L : E →L[ℝ] ℝ) {t : RealSpace k} (ht : t ∈ U) :
    IntegrableOn (S.scalar L t) (source U n t) := by
  rw [source_eq ht]
  exact L.integrable_comp (S.extended_integrable ht)

theorem scalar_value [CompleteSpace E] (L : E →L[ℝ] ℝ) {t : RealSpace k} (ht : t ∈ U) :
    Volumes.value (source U n) (S.scalar L) t = L (S.value t) := by
  rw [Volumes.value,source_eq ht]
  change (∫ x in simplex n, L (density (S.extended t) (S.omega t) x)) = _
  rw [L.integral_comp_comm (S.extended_integrable ht)]
  exact congrArg L (simplex_congr (S.extended_agrees ht) (fun _ _ => rfl))

theorem integrand {L : E →L[ℝ] ℝ} (hL : S.Coefficients L H) :
    Signs (familyGraph (source U n) (S.scalar L)) (densityCost k n m D H) := by
  obtain ⟨W,hw,hW⟩ := hL
  exact density_signs S.graph hw (fun t x hx => hW t x (mem_box.mp hx).1 (mem_box.mp hx).2)

def inputSize (k n m D H : ℕ) := max (k+(n+1)) (densityCost k n m D H)

theorem integral_cost [CompleteSpace E] {L : E →L[ℝ] ℝ} (hL : S.Coefficients L H)
    (hA : inputSize k n m D H ≤ A) {P : ℕ → ℕ} (hP : IntegralBound P) :
    GraphOn U (fun t (_ : Fin 1) => L (S.value t)) (P A+(1+k)) (P A+2) := by
  obtain ⟨q,hq,hb⟩ := Tests.formula (S.integrand hL)
  have hc := (hP A _ _ _ _ ((le_max_left _ _).trans hA) ((le_max_right _ _).trans hA) le_rfl
    q _ _ hb hq).1
  let j := Fin.castAdd k (0 : Fin 1)
  have hh := graph_copy hc (Copy.right 1 k) j
  refine ⟨_,hh,fun t ht v => ?_⟩
  simp only [mem_ofPred_eq,back_app,j,Fin.append_left,S.scalar_value L ht]
  exact ⟨fun hv => funext fun i => (congrArg v (Fin.eq_zero i)).trans hv.2,
    fun he => ⟨S.scalar_integrable L ht,congrFun he 0⟩⟩

end Family


end SharpPeriods.Cycles
