module

public import PeriodStokes.Flux
public import PeriodStokes.Orientation
public import PeriodStokes.Partial
public import PeriodStokes.Reindex
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

@[expose] public section

/-!
# Stokes' formula on the simplex for Lipschitz forms
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

variable {k n m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def atVector (v : Fin n → RealSpace m) : Form n m E →L[ℝ] E where
  toFun w := w v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const _

def coeff (ω : RealSpace (n+1) → Form n (n+1) E) (i : Fin (n+1)) (x : RealSpace (n+1)) :=
  ω x (i.removeNth (frame (n+1)))

def dc (ω : RealSpace (n+1) → Form n (n+1) E) (i : Fin (n+1)) (x : RealSpace (n+1)) :=
  fderiv ℝ (coeff ω i) x (frame (n+1) i)

def sign (i : Fin k) := (-1 : ℝ)^i.val

theorem signed (i : Fin k) (x : E) : (-1 : ℤ)^i.val • x = sign i • x := by
  rw [← Int.cast_smul_eq_zsmul ℝ,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rfl

variable {ω : RealSpace (n+1) → Form n (n+1) E} {K : NNReal}

theorem coeff_lip (h : LipschitzOnWith K ω (simplex (n+1))) (i : Fin (n+1)) :
    ∃ k, LipschitzOnWith k (coeff ω i) (simplex (n+1)) :=
  ⟨_,(atVector (E := E) (i.removeNth (frame (n+1)))).lipschitzWith.comp_lipschitzOnWith h⟩

theorem coeff_diff (i : Fin (n+1)) {x} (hx : DifferentiableAt ℝ ω x) :
    DifferentiableAt ℝ (coeff ω i) x :=
  (atVector (E := E) (i.removeNth (frame (n+1)))).differentiableAt.comp x hx

theorem coeff_upper (h : LipschitzOnWith K ω (simplex (n+1))) (i j : Fin (n+1)) :
    IntegrableOn (fun x => coeff ω i (top j x)) (simplex n) := by
  have hc := (coeff_lip h i).choose_spec.continuousOn
  exact (hc.comp (fun x _ => (top_derivative j x).continuousAt.continuousWithinAt) (top_mem j)).integrableOn_compact
    (compact_simplex n)

theorem coeff_lower (h : LipschitzOnWith K ω (simplex (n+1))) (i : Fin (n+1)) :
    IntegrableOn (fun x => coeff ω i (bottom i x)) (simplex n) := by
  have hc := (coeff_lip h i).choose_spec.continuousOn
  exact (hc.comp (fun x _ => (bottom_derivative i x).continuousAt.continuousWithinAt) (bottom_mem i)).integrableOn_compact
    (compact_simplex n)

theorem lower_density (i : Fin (n+1)) (x : RealSpace n) :
    density (bottom i) ω x = coeff ω i (bottom i x) := by
  rw [density,(bottom_derivative i x).fderiv,bottom_columns]
  rfl

theorem upper_density (x : RealSpace n) :
    density (top 0) ω x = ∑ i : Fin (n+1), sign i • coeff ω i (top 0 x) := by
  rw [density,(top_derivative 0 x).fderiv,orientation]
  simp only [signed,coeff]

theorem interior_value {x} (hx : DifferentiableAt ℝ ω x) :
    extDeriv ω x (frame (n+1)) = ∑ i : Fin (n+1), sign i • dc ω i x := by
  rw [extDeriv_apply hx]
  simp only [signed]
  rfl

variable [FiniteDimensional ℝ E]

theorem divergence (h : LipschitzOnWith K ω (simplex (n+1)))
    (ha : ∀ᵐ x : RealSpace (n+1), x ∈ simplex (n+1) → DifferentiableAt ℝ ω x) :
    ∫ x in simplex (n+1), extDeriv ω x (frame (n+1)) =
      simplexIntegral (top 0) ω - ∑ i : Fin (n+1), sign i • simplexIntegral (bottom i) ω := by
  have hd (i) : IntegrableOn (dc ω i) (simplex (n+1)) :=
    derivative_integrable (coeff_lip h i).choose_spec _
  have he (i) : (∫ x in simplex (n+1), dc ω i x) =
      (∫ y in simplex n, coeff ω i (top 0 y)) - simplexIntegral (bottom i) ω := by
    rw [flux i (coeff_lip h i).choose_spec (hd i) (ha.mono (fun _ hx hxs => ⟨coeff_diff i (hx hxs),rfl⟩)),
      integral_sub (coeff_upper h i i) (coeff_lower h i),integral_top i 0, simplexIntegral]
    simp only [lower_density]
  have ht : simplexIntegral (top 0) ω =
      ∑ i : Fin (n+1), sign i • ∫ y in simplex n, coeff ω i (top 0 y) := by
    simp only [simplexIntegral,upper_density]
    have hI (i) : IntegrableOn (fun x => sign i • coeff ω i (top 0 x)) (simplex n) :=
      (coeff_upper h i 0).smul (sign i)
    rw [integral_finsetSum _ (fun i _ => hI i)]
    simp only [integral_smul]
  calc
    _ = ∫ x in simplex (n+1), ∑ i : Fin (n+1), sign i • dc ω i x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem (compact_simplex _).isClosed.measurableSet] with x hx hm
      exact interior_value (hx hm)
    _ = _ := by
      have hI (i) : IntegrableOn (fun x => sign i • dc ω i x) (simplex (n+1)) := (hd i).smul (sign i)
      rw [integral_finsetSum _ (fun i _ => hI i)]
      simp only [integral_smul,he,smul_sub,Finset.sum_sub_distrib,ht]

end SharpPeriods.Stokes
