module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PeriodTransport.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integrability of the positive inverse square root

After testing with all labels, the regularized integrand is bounded
by a continuous function on the compact region. Fatou's lemma gives
integrability of the limiting density, including at crossings.
-/

namespace SharpPeriods.Transport

open Set MeasureTheory Filter
open scoped Topology ENNReal

set_option autoImplicit false

noncomputable section

/-!
## Testing the divergence identity with products of labels

A unit lift, multiplied by the label it translates, gives a vertical
field. Its divergence introduces a constant term. The lower bound on
logarithmic slopes then lets us insert an extra label under the integral.
-/

section Kernel

variable {m q : ℕ} {P : Labels m q} {K : Set (Space m)}

structure Kernel (K : Set (Space m)) (P : Labels m q) where
  value : Space m → ℝ
  slope : Labels m q
  smooth : ContDiff ℝ 1 value
  nonneg : ∀ x, 0 ≤ value x
  support : ∀ x i, P i x ≤ 0 → value x = 0
  vanishes : Vanishes K value
  action : ∀ (L : Lift K P 0) x, x ∈ K → act L.b value x = value x * ∑ i, slope i x * L.c i x
  slopes : ∀ i x, -(3/4) ≤ slope i x ∧ slope i x ≤ 2

theorem Lift.eq_vertical (L : Lift K P 0) {x : Space m} (hx : x ∈ K) (i : Fin q) :
    act L.b (P i) x = L.c i x * P i x := by simpa using L.eqn x hx i

def ordinary (hp : ∀ i, ContDiff ℝ 1 (P i)) (ha : Away K P) (n : ℕ) : Kernel K P where
  value := rho P n
  slope := beta P n
  smooth := rho_smooth P hp n
  nonneg x := (rho_range P n x).1
  support _ _ h := rho_zero P h n
  vanishes := ha.vanishes (fun i => (hp i).continuous) n
  action L x hx := rho_derivative (fun i => (hp i).differentiable one_ne_zero x)
    (L.eq_vertical hx) n
  slopes i x := ⟨le_trans (by norm_num) (beta_range P n i x).1,(beta_range P n i x).2⟩

def size (b : Field m) (c : Labels m q) (x : Space m) : ℝ :=
  |divg b x| + 4 * ∑ i, |c i x|

namespace Kernel

variable (D : Kernel K P)

def tested (s : Finset (Fin q)) (x : Space m) := D.value x * test P s x

theorem tested_smooth (hp : ∀ i, ContDiff ℝ 1 (P i)) (s : Finset (Fin q)) :
    ContDiff ℝ 1 (D.tested s) := D.smooth.mul (test_smooth hp s)

theorem tested_nonneg (s : Finset (Fin q)) (x : Space m) : 0 ≤ D.tested s x := by
  by_cases h : ∀ i, 0 < P i x
  · exact mul_nonneg (D.nonneg x) (Finset.prod_nonneg fun i _ => (h i).le)
  push Not at h
  obtain ⟨i,hi⟩ := h
  simp [tested,D.support x i hi]

variable {j : Fin q} (L : Lift K P (unit m j)) {s : Finset (Fin q)}

def coefficient (s : Finset (Fin q)) (x : Space m) :=
  divg L.b x + L.c j x + ∑ i ∈ s, L.c i x + ∑ i, D.slope i x * L.c i x

theorem coefficient_le (x : Space m) : D.coefficient L s x ≤ size L.b L.c x := by
  have h₁ : L.c j x ≤ ∑ i, |L.c i x| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (L.c i x)) (Finset.mem_univ j))
  have h₂ : ∑ i ∈ s, L.c i x ≤ ∑ i, |L.c i x| :=
    (Finset.sum_le_sum fun i _ => le_abs_self (L.c i x)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _)
  have h₃ : ∑ i, D.slope i x * L.c i x ≤ 2 * ∑ i, |L.c i x| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    have h := D.slopes i x
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [h.1],h.2⟩) (abs_nonneg _)
  unfold coefficient size
  linarith [le_abs_self (divg L.b x)]

theorem balance (hp : ∀ i, ContDiff ℝ 1 (P i)) (hj : j ∉ s) {x : Space m} (hx : x ∈ K) :
    act (scale (P j) L.b) (D.tested s) x + D.tested s x * divg (scale (P j) L.b) x =
      D.tested (insert j s) x * D.coefficient L s x - D.tested s x * (1+D.slope j x) := by
  let M := L.vertical (hp j)
  have hd : act M.b (test P s) x = test P s x * ∑ i ∈ s, M.c i x :=
    test_derivative (fun i => (hp i).differentiable one_ne_zero x) (M.eq_vertical hx) s
  have hh := D.action M x hx
  have hu : act L.b (P j) x = L.c j x * P j x - 1 := by
    simpa [unit] using eq_sub_of_add_eq' (L.eqn x hx j)
  have hs : ∑ i ∈ s, M.c i x = P j x * ∑ i ∈ s, L.c i x := by
    simp [M,Lift.vertical,unit,Finset.sum_sub_distrib,hj,Finset.mul_sum]
  have ht : ∑ i, D.slope i x * M.c i x =
      P j x * (∑ i, D.slope i x * L.c i x) - D.slope j x := by
    simp [M,Lift.vertical,unit,mul_sub,Finset.sum_sub_distrib,mul_ite,Finset.mul_sum,mul_left_comm]
  rw [hs] at hd
  rw [ht] at hh
  have hi : test P (insert j s) x = P j x * test P s x := Finset.prod_insert hj
  rw [divg_scale (hp j) L.smooth,hu]
  change act M.b (D.tested s) x + _ = _
  unfold tested coefficient
  rw [act_mul D.smooth (test_smooth hp s),hd,hh,hi]
  ring

end Kernel

end Kernel

/-!
## Uniform mass bounds by insertion of labels
-/

section Bound

variable {m q : ℕ} {P : Labels m q} {K : Set (Space m)} {C : ℝ}

def Controlled (K : Set (Space m)) (P : Labels m q) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ j, ∃ L : Lift K P (unit m j), ∀ x ∈ K, size L.b L.c x ≤ C

theorem size_continuous {v : Labels m q} (L : Lift K P v) :
    Continuous (size L.b L.c) :=
  (divg_continuous L.smooth).abs.add
    (continuous_const.mul (continuous_finsetSum _ fun i _ => (L.cont i).abs))

theorem controlled_of_units (hk : IsCompact K) (hu : ∀ j, Nonempty (Lift K P (unit m j))) :
    ∃ C, Controlled K P C := by
  let L j := Classical.choice (hu j)
  obtain ⟨C,hC⟩ := hk.bddAbove_image
    (continuous_finsetSum Finset.univ fun j _ => (size_continuous (L j)).abs).continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun j => ⟨L j, fun x hx => ?_⟩⟩
  exact (le_abs_self _).trans ((Finset.single_le_sum
    (fun i _ => abs_nonneg (size (L i).b (L i).c x)) (Finset.mem_univ j)).trans
      ((hC ⟨x,hx,rfl⟩).trans (le_max_right _ _)))

namespace Kernel

variable (D : Kernel K P) (hk : IsCompact K) (hp : ∀ i, ContDiff ℝ 1 (P i))
  (hC : Controlled K P C)

include hk hp hC in
theorem insert_bound {j : Fin q} {s : Finset (Fin q)} (hj : j ∉ s) :
    (∫ x in K, D.tested s x) ≤ (4*C) * ∫ x in K, D.tested (insert j s) x := by
  obtain ⟨L,hL⟩ := hC.2 j
  let b := scale (P j) L.b
  have hb k : ContDiff ℝ 1 (b k) := (hp j).mul (L.smooth k)
  have hg := D.tested_smooth hp s
  have hz : Vanishes K (D.tested s) := D.vanishes.mul _
  have he := integral_divergence hk hg hz hb
  have h₁ := (act_continuous (fun k => (hb k).continuous) hg).add
    (hg.continuous.mul (divg_continuous hb))
  have hI (t) : IntegrableOn (D.tested t) K := (D.tested_smooth hp t).continuous.continuousOn.integrableOn_compact hk
  have h := setIntegral_mono_on (h₁.continuousOn.integrableOn_compact hk)
    (((hI (insert j s)).const_mul C).sub ((hI s).const_mul (1/4 : ℝ))) hk.measurableSet
    (show ∀ x ∈ K, act b (D.tested s) x + D.tested s x * divg b x ≤
      C * D.tested (insert j s) x - (1/4) * D.tested s x by
      intro x hx
      rw [D.balance L hp hj hx]
      have h₂ := mul_le_mul_of_nonneg_left
        ((D.coefficient_le L (s := s) x).trans (hL x hx)) (D.tested_nonneg (insert j s) x)
      have h₃ := mul_le_mul_of_nonneg_left
        (show (1/4 : ℝ) ≤ 1+D.slope j x by linarith [(D.slopes j x).1]) (D.tested_nonneg s x)
      linarith)
  change (∫ x in K, act b (D.tested s) x + D.tested s x * divg b x) ≤
    ∫ x in K, C * D.tested (insert j s) x - (1/4) * D.tested s x at h
  rw [he,integral_sub ((hI _).const_mul _) ((hI _).const_mul _),
    integral_const_mul,integral_const_mul] at h
  linarith

include hk hp hC in
theorem tested_bound (s : Finset (Fin q)) :
    (∫ x in K, D.value x) ≤ (4*C)^s.card * ∫ x in K, D.tested s x := by
  induction s using Finset.induction_on with
  | empty => simp [tested,test]
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj,pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (D.insert_bound hk hp hC hj)
      (pow_nonneg (mul_nonneg (by norm_num) hC.1) _))

include hk hp hC in
theorem value_bound {B : ℝ} (hB : ∀ x ∈ K, D.tested Finset.univ x ≤ B) :
    (∫ x in K, D.value x) ≤ (4*C)^q * (volume.real K * B) := by
  have h := D.tested_bound hk hp hC Finset.univ
  rw [Finset.card_fin] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (mul_nonneg (by norm_num) hC.1) _))
  have h' := setIntegral_mono_on (μ := volume)
    ((D.tested_smooth hp _).continuous.continuousOn.integrableOn_compact hk)
    (integrableOn_const hk.measure_lt_top.ne) hk.measurableSet hB
  simpa using h'

end Kernel

end Bound

/-!
## Integrability of the positive inverse square root
-/

section Integrability

theorem integrable_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : ℕ → X → ℝ} {f : X → ℝ} {M : ℝ} (hm : AEStronglyMeasurable f μ)
    (hg : ∀ n, Integrable (g n) μ) (hl : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (hM : ∀ n, ∫ x, ‖g n x‖ ∂μ ≤ M) : Integrable f μ := by
  refine ⟨hm,?_⟩
  calc
    (∫⁻ x, ‖f x‖ₑ ∂μ) = ∫⁻ x, liminf (fun n => ‖g n x‖ₑ) atTop ∂μ :=
      lintegral_congr fun x => (hl x).enorm.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, ‖g n x‖ₑ ∂μ) atTop :=
      lintegral_liminf_le' fun n => (hg n).1.enorm
    _ ≤ ENNReal.ofReal M := by
      refine liminf_le_of_frequently_le' (.of_forall fun n => ?_)
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hg n)]
      exact ENNReal.ofReal_le_ofReal (hM n)
    _ < ⊤ := ENNReal.ofReal_lt_top

def cap (t : ℝ) := Real.sqrt t + Real.sqrt (Real.sqrt t)

theorem cap_nonneg (t : ℝ) : 0 ≤ cap t := by unfold cap; positivity

theorem cap_continuous : Continuous cap :=
  Real.continuous_sqrt.add (Real.continuous_sqrt.comp Real.continuous_sqrt)

variable {m q : ℕ} {P : Labels m q} {K : Set (Space m)}

def envelope (P : Labels m q) (x : Space m) := ∏ i, cap (P i x)

theorem envelope_continuous (h : ∀ i, Continuous (P i)) : Continuous (envelope P) :=
  continuous_finsetProd _ fun i _ => cap_continuous.comp (h i)

theorem density_measurable (h : ∀ i, Continuous (P i)) : Measurable (density P) := by
  unfold density weight
  fun_prop

theorem full_nonneg (n : ℕ) (t : ℝ) : 0 ≤ t * factor (eps n) t := by
  rcases le_or_gt t 0 with h|h
  · simp [factor_zero h]
  · exact mul_nonneg h.le (factor_range (eps_pos n) t).1

theorem full_le (n : ℕ) (t : ℝ) : t * factor (eps n) t ≤ cap t :=
  (factor_times n t).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))

theorem full_eq (P : Labels m q) (n : ℕ) (x : Space m) :
    rho P n x * test P Finset.univ x = ∏ i, P i x * factor (eps n) (P i x) := by
  rw [Finset.prod_mul_distrib,mul_comm]
  rfl

theorem full_bound (P : Labels m q) (n : ℕ) (x : Space m) :
    rho P n x * test P Finset.univ x ≤ envelope P x := by
  rw [full_eq]
  exact Finset.prod_le_prod₀ (fun _ _ => full_nonneg _ _) (fun _ _ => full_le _ _)

theorem integrable_density (hk : IsCompact K) (hp : ∀ i, ContDiff ℝ 1 (P i))
    (ha : Away K P) (hu : ∀ j, Nonempty (Lift K P (unit m j))) :
    IntegrableOn (density P) K := by
  obtain ⟨C,hC⟩ := controlled_of_units hk hu
  obtain ⟨B,hB⟩ := hk.bddAbove_image (envelope_continuous fun i => (hp i).continuous).continuousOn
  refine integrable_limit (M := (4*C)^q * (volume.real K * B))
    (density_measurable fun i => (hp i).continuous).aestronglyMeasurable
    (fun n => (rho_smooth P hp n).continuous.continuousOn.integrableOn_compact hk)
    (rho_limit P) fun n => ?_
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (rho_range P n _).1]
  exact (ordinary hp ha n).value_bound hk hp hC
    (fun x hx => (full_bound P n x).trans (hB ⟨x,hx,rfl⟩))

def moment (K : Set (Space m)) (P : Labels m q) (f : Space m → ℝ) :=
  ∫ x in K, f x * density P x

def approx (K : Set (Space m)) (P : Labels m q) (n : ℕ) (f : Space m → ℝ) :=
  ∫ x in K, f x * rho P n x

theorem integrable_moment (hk : IsCompact K) (hi : IntegrableOn (density P) K)
    {f : Space m → ℝ} (hf : Continuous f) : IntegrableOn (fun x => f x * density P x) K := by
  obtain ⟨B,hB⟩ := hk.bddAbove_image hf.norm.continuousOn
  apply hi.bdd_mul hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  exact hB ⟨x,hx,rfl⟩

theorem approx_limit (hk : IsCompact K) (hp : ∀ i, ContDiff ℝ 1 (P i))
    (hi : IntegrableOn (density P) K) {f : Space m → ℝ} (hf : Continuous f) :
    Tendsto (fun n => approx K P n f) atTop (𝓝 (moment K P f)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => |f x| * density P x)
    (fun n => (hf.mul (rho_smooth P hp n).continuous).aestronglyMeasurable)
    (integrable_moment hk hi hf.abs) (fun n => .of_forall fun x => ?_)
    (.of_forall fun x => (rho_limit P x).const_mul (f x))
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (rho_range P n x).1]
  exact mul_le_mul_of_nonneg_left (rho_range P n x).2 (abs_nonneg _)

end Integrability

end
end SharpPeriods.Transport
