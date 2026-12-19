module

public import PeriodTransport.Mass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform decay of the mass deficit
-/

namespace SharpPeriods.Transport

open Filter Set MeasureTheory
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Uniform control near a vanishing label

The eighth root of the regularization error dominates that error.
Its logarithmic slope is bounded below by −1/4. Multiplication by
this weight thus preserves the slope estimate for testing against
the unit lifts.
-/

section Tilt

def root (t : ℝ) := Real.sqrt (Real.sqrt (Real.sqrt t))

def tilt (n : ℕ) (t : ℝ) := root (error (eps n) t)

def correction (n : ℕ) (t : ℝ) := (error (eps n) t - 1)/4

theorem root_nonneg (t : ℝ) : 0 ≤ root t := Real.sqrt_nonneg _

theorem root_eighth {t : ℝ} (h : 0 ≤ t) : root t ^ 8 = t := by
  unfold root
  rw [show 8 = (2*2)*2 from rfl,pow_mul,pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt h]

theorem root_limit : Tendsto (fun n => root (eps n)) atTop (𝓝 0) := by
  have hc : Continuous root := Real.continuous_sqrt.comp
    (Real.continuous_sqrt.comp Real.continuous_sqrt)
  have he : root 0 = 0 := by simp [root]
  simpa [he,Function.comp_def] using (hc.tendsto 0).comp eps_limit

theorem tilt_eighth (n : ℕ) (t : ℝ) : tilt n t ^ 8 = error (eps n) t :=
  root_eighth (error_range (eps_pos n) t).1

theorem tilt_pos (n : ℕ) (t : ℝ) : 0 < tilt n t := by
  have he := eps_pos n
  unfold tilt root error
  positivity

theorem tilt_dominates (n : ℕ) (t : ℝ) : error (eps n) t ≤ tilt n t := by
  have h := error_range (eps_pos n) t
  have hh : tilt n t ≤ 1 := by
    unfold tilt root
    simpa using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h.2))
  rw [← tilt_eighth n t,pow_succ]
  exact mul_le_of_le_one_left (tilt_pos n t).le (pow_le_one₀ (tilt_pos n t).le hh)

theorem correction_range (n : ℕ) (t : ℝ) : -(1/4) ≤ correction n t ∧ correction n t ≤ 0 := by
  obtain ⟨hl,hu⟩ := error_range (eps_pos n) t
  unfold correction
  constructor <;> linarith

theorem tilt_smooth (n : ℕ) : ContDiff ℝ 1 (tilt n) := by
  have he := eps_pos n
  have hc : ContDiff ℝ 1 (error (eps n)) :=
    contDiff_const.div ((contDiff_id.pow 2).add contDiff_const) fun _ => by positivity
  have hh (t : ℝ) : 0 < error (eps n) t := by unfold error; positivity
  exact ((hc.sqrt (fun t => (hh t).ne')).sqrt
    (fun t => (Real.sqrt_pos.mpr (hh t)).ne')).sqrt
    (fun t => (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hh t))).ne')

theorem tilt_deriv (n : ℕ) (t : ℝ) : t * deriv (tilt n) t = correction n t * tilt n t := by
  have he := eps_pos n
  have hne : t^2 + eps n ≠ 0 := by positivity
  have hd := ((tilt_smooth n).differentiable one_ne_zero t).hasDerivAt.fun_pow 8
  have hh : (fun y => tilt n y ^ 8) = error (eps n) := funext (tilt_eighth n)
  rw [hh] at hd
  have hd' := (hasDerivAt_const t (eps n)).div
    (((hasDerivAt_id' t).fun_pow 2).add_const (eps n)) hne
  have h := hd.unique hd'
  have ht := tilt_eighth n t
  apply mul_left_cancel₀ (pow_ne_zero 7 (tilt_pos n t).ne')
  unfold correction error at *
  field_simp at h ht ⊢
  apply mul_left_cancel₀ hne
  linear_combination t/2 * h + t^2 * ht

theorem tilt_decay (n : ℕ) (t : ℝ) :
    Real.sqrt t * tilt n t ≤ Real.sqrt (Real.sqrt t) * root (eps n) := by
  have he := eps_pos n
  have hrt := root_nonneg (eps n)
  rcases le_or_gt t 0 with hn|ht
  · simp [Real.sqrt_eq_zero_of_nonpos hn]
  apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
  rw [mul_pow,mul_pow,tilt_eighth,root_eighth he.le]
  rw [show 8 = (2*2)*2 from rfl]
  simp only [pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt ht.le]
  have h : t^2 * error (eps n) t ≤ eps n := by
    unfold error
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg t)]

end Tilt

/-!
## Weighted mass estimate
-/

section Tilted

variable {m q : ℕ} {P : Labels m q} {K : Set (Space m)}

def tilted (hp : ∀ i, ContDiff ℝ 1 (P i)) (ha : Away K P) (n r : ℕ) (j : Fin q) :
    Kernel K P where
  value x := rho P n x * tilt r (P j x)
  slope i x := beta P n i x + if i = j then correction r (P j x) else 0
  smooth := (rho_smooth P hp n).mul ((tilt_smooth r).comp (hp j))
  nonneg x := mul_nonneg (rho_range P n x).1 (tilt_pos _ _).le
  support x i h := by rw [rho_zero P h n,zero_mul]
  vanishes := (ha.vanishes (fun i => (hp i).continuous) n).mul _
  action L x hx := by
    let f := tilt r ∘ P j
    have hf : ContDiff ℝ 1 f := (tilt_smooth r).comp (hp j)
    have hd : act L.b f x = f x * (correction r (P j x) * L.c j x) := by
      unfold act f
      rw [fderiv_comp x ((tilt_smooth r).differentiable one_ne_zero _) ((hp j).differentiable one_ne_zero x),
        ContinuousLinearMap.comp_apply,fderiv_eq_smul_deriv,smul_eq_mul]
      change act L.b (P j) x * _ = _
      rw [L.eq_vertical hx,mul_assoc,tilt_deriv]
      simp only [Function.comp_apply]; ring
    have hh : act L.b (rho P n) x = rho P n x * ∑ i, beta P n i x * L.c i x :=
      (ordinary hp ha n).action L x hx
    change act L.b (fun y => rho P n y * f y) x = (rho P n x * f x) * _
    rw [act_mul (rho_smooth P hp n) hf,hd,hh]
    simp [add_mul,Finset.sum_add_distrib,ite_mul]
    ring
  slopes i x := by
    obtain ⟨hl,hu⟩ := beta_range P n i x
    obtain ⟨cl,cu⟩ := correction_range r (P j x)
    split_ifs <;> constructor <;> linarith

theorem tilted_full (hp : ∀ i, ContDiff ℝ 1 (P i)) (ha : Away K P)
    (n r : ℕ) (j : Fin q) (x : Space m) :
    (tilted hp ha n r j).tested Finset.univ x ≤ root (eps r) * envelope P x := by
  have h : P j x * factor (eps n) (P j x) * tilt r (P j x) ≤ root (eps r) * cap (P j x) :=
    (mul_le_mul_of_nonneg_right (factor_times n _) (tilt_pos _ _).le).trans
      ((tilt_decay r _).trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (root_nonneg _)))
  change rho P n x * tilt r (P j x) * test P Finset.univ x ≤ _
  rw [mul_right_comm,full_eq,envelope,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => cap (P i x)) (Finset.mem_univ j),mul_right_comm,← mul_assoc]
  exact mul_le_mul h (Finset.prod_le_prod₀ (fun _ _ => full_nonneg _ _) (fun _ _ => full_le _ _))
    (Finset.prod_nonneg (fun _ _ => full_nonneg _ _)) (mul_nonneg (root_nonneg _) (cap_nonneg _))

theorem tilted_bound (hk : IsCompact K) (hp : ∀ i, ContDiff ℝ 1 (P i))
    (ha : Away K P) {C B : ℝ} (hC : Controlled K P C) (hB : ∀ x ∈ K, envelope P x ≤ B)
    (hi : IntegrableOn (density P) K) (r : ℕ) (j : Fin q) :
    moment K P (tilt r ∘ P j) ≤ (4*C)^q * (volume.real K * (root (eps r) * B)) := by
  apply le_of_tendsto (approx_limit hk hp hi ((tilt_smooth r).comp (hp j)).continuous)
  refine .of_forall fun n => ?_
  have h := (tilted hp ha n r j).value_bound hk hp hC (fun x hx =>
    (tilted_full hp ha n r j x).trans (mul_le_mul_of_nonneg_left (hB x hx) (root_nonneg _)))
  simpa only [approx,tilted,Function.comp_apply,mul_comm] using h

end Tilted

/-!
## Uniform decay of the mass deficit
-/

section Deficit

variable {m q : ℕ} {K : Set (Space m)} {P : Labels m q}

theorem complement_bound (u : Fin q → ℝ) (n : ℕ) (s : Finset (Fin q)) :
    1 - ∏ i ∈ s, (1-error (eps n) (u i)) ≤ ∑ i ∈ s, tilt n (u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj]
    obtain ⟨hl,hu⟩ := error_range (eps_pos n) (u j)
    have hs : 0 ≤ ∑ i ∈ s, tilt n (u i) := Finset.sum_nonneg fun _ _ => (tilt_pos _ _).le
    have h := (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hu)).trans
      (mul_le_of_le_one_left hs (by linarith))
    linarith [tilt_dominates n (u j)]

theorem deficit_pointwise (P : Labels m q) (n : ℕ) (x : Space m) :
    density P x - rho P n x ≤ ∑ i, tilt n (P i x) * density P x := by
  have he : rho P n x = (∏ i, (1-error (eps n) (P i x))) * density P x := by
    unfold rho density
    simp_rw [factor_eq (eps_pos n)]
    exact Finset.prod_mul_distrib
  have h := mul_le_mul_of_nonneg_right
    (complement_bound (fun i => P i x) n Finset.univ) (density_nonneg P x)
  simpa only [sub_mul,one_mul,← he,Finset.sum_mul] using h

def deficit (K : Set (Space m)) (P : Labels m q) (n : ℕ) :=
  ∫ x in K, density P x - rho P n x

theorem deficit_nonneg (K : Set (Space m)) (P : Labels m q) (n : ℕ) :
    0 ≤ deficit K P n := integral_nonneg (fun x => sub_nonneg.mpr (rho_range P n x).2)

theorem deficit_bound (hk : IsCompact K) (hp : ∀ i, ContDiff ℝ 1 (P i))
    (ha : Away K P) {C B : ℝ} (hC : Controlled K P C) (hB : ∀ x ∈ K, envelope P x ≤ B)
    (hi : IntegrableOn (density P) K) (n : ℕ) :
    deficit K P n ≤ (q : ℝ) * (4*C)^q * volume.real K * B * root (eps n) := by
  have h₁ : IntegrableOn (fun x => density P x-rho P n x) K :=
    hi.sub ((rho_smooth P hp n).continuous.continuousOn.integrableOn_compact hk)
  have h₂ (j : Fin q) : IntegrableOn (fun x => tilt n (P j x) * density P x) K :=
    integrable_moment hk hi ((tilt_smooth n).comp (hp j)).continuous
  calc
    deficit K P n ≤ ∫ x in K, ∑ j, tilt n (P j x) * density P x :=
      integral_mono h₁ (integrable_finsetSum _ fun j _ => h₂ j) (deficit_pointwise P n)
    _ = ∑ j, moment K P (tilt n ∘ P j) := integral_finsetSum _ fun j _ => h₂ j
    _ ≤ ∑ _ : Fin q, (4*C)^q * (volume.real K * (root (eps n) * B)) :=
      Finset.sum_le_sum fun j _ => tilted_bound hk hp ha hC hB hi n j
    _ = _ := by simp; ring

end Deficit

end
end SharpPeriods.Transport
