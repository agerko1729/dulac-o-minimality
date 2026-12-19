module

public import PeriodTransport.Divergence
public import PeriodTransport.Density
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lift equations and their action on products
-/

namespace SharpPeriods.Transport

open Filter Set MeasureTheory
open scoped Topology

set_option autoImplicit false

noncomputable section

section Products

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {q : ℕ} {P : Fin q → X → ℝ}

def test (P : Fin q → X → ℝ) (s : Finset (Fin q)) (x : X) := ∏ i ∈ s, P i x

theorem test_smooth (h : ∀ i, ContDiff ℝ 1 (P i)) (s : Finset (Fin q)) :
    ContDiff ℝ 1 (test P s) := contDiff_prod fun i _ => h i

theorem test_derivative {x v : X} {c : Fin q → ℝ}
    (h : ∀ i, DifferentiableAt ℝ (P i) x)
    (hc : ∀ i, fderiv ℝ (P i) x v = c i * P i x) (s : Finset (Fin q)) :
    fderiv ℝ (test P s) x v = test P s x * ∑ i ∈ s, c i := by
  induction s using Finset.induction_on with
  | empty =>
    have he : test P ∅ = fun _ => (1 : ℝ) := funext fun _ => Finset.prod_empty
    simp [he]
  | @insert i s hi ih =>
    have he : test P (insert i s) = fun y => P i y * test P s y :=
      funext fun _ => Finset.prod_insert hi
    have hd : DifferentiableAt ℝ (test P s) x := by
      unfold test
      fun_prop
    rw [he,fderiv_fun_mul (h i) hd,Finset.sum_insert hi]
    simp only [add_apply,smul_apply,smul_eq_mul,hc,ih]
    ring

theorem rho_derivative {x v : X} {c : Fin q → ℝ}
    (h : ∀ i, DifferentiableAt ℝ (P i) x)
    (hc : ∀ i, fderiv ℝ (P i) x v = c i * P i x) (n : ℕ) :
    fderiv ℝ (rho P n) x v = rho P n x * ∑ i, beta P n i x * c i := by
  let Q i := factor (eps n) ∘ P i
  have hs := (factor_smooth (eps_pos n)).differentiable one_ne_zero
  have hQ (i) : DifferentiableAt ℝ (Q i) x := (hs _).comp x (h i)
  have hcQ (i) : fderiv ℝ (Q i) x v = (beta P n i x * c i) * Q i x := by
    unfold Q beta
    rw [fderiv_comp x (hs _) (h i),ContinuousLinearMap.comp_apply,fderiv_eq_smul_deriv,
      smul_eq_mul,hc,mul_assoc,factor_deriv (eps_pos n)]
    simp only [Function.comp_apply]
    ring
  exact test_derivative hQ hcQ Finset.univ

end Products

variable {m q : ℕ} {P : Labels m q} {K : Set (Space m)}

def Away (K : Set (Space m)) (P : Labels m q) : Prop :=
  ∀ x ∈ frontier K, ∃ i, P i x < 0

theorem Away.vanishes (ha : Away K P) (hp : ∀ i, Continuous (P i)) (n : ℕ) :
    Vanishes K (rho P n) := by
  intro x hx
  obtain ⟨i,hi⟩ := ha x hx
  filter_upwards [(hp i).continuousAt.eventually_lt continuousAt_const hi] with y hy
  exact rho_zero P hy.le n

structure Lift (K : Set (Space m)) (P v : Labels m q) where
  b : Field m
  c : Labels m q
  smooth : ∀ k, ContDiff ℝ 1 (b k)
  cont : ∀ i, Continuous (c i)
  eqn : ∀ x ∈ K, ∀ i, v i x + act b (P i) x = c i x * P i x

def unit (m : ℕ) (j : Fin q) : Labels m q := fun i _ => if i = j then 1 else 0

variable {b : Field m} {f g : Space m → ℝ}

theorem act_mul (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x : Space m) :
    act b (fun y => f y * g y) x = f x * act b g x + g x * act b f x := by
  unfold act
  rw [fderiv_fun_mul (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  simp

def scale (f : Space m → ℝ) (b : Field m) : Field m := fun k x => f x * b k x

theorem act_scale (x : Space m) : act (scale f b) g x = f x * act b g x := by
  simp only [act_sum,scale,Finset.mul_sum,mul_assoc]

theorem divg_scale (hf : ContDiff ℝ 1 f) (hb : ∀ k, ContDiff ℝ 1 (b k)) (x : Space m) :
    divg (scale f b) x = f x * divg b x + act b f x := by
  rw [act_sum,divg,divg,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold dir scale
  rw [fderiv_fun_mul (hf.differentiable one_ne_zero x) ((hb k).differentiable one_ne_zero x)]
  simp

/-- Multiplying the unit lift by the corresponding label makes it vertical. -/
def Lift.vertical {j : Fin q} (L : Lift K P (unit m j)) (hp : ContDiff ℝ 1 (P j)) :
    Lift K P 0 where
  b := scale (P j) L.b
  c i x := P j x * L.c i x - unit m j i x
  smooth k := hp.mul (L.smooth k)
  cont i := (hp.continuous.mul (L.cont i)).sub continuous_const
  eqn x hx i := by
    simp only [Pi.zero_apply,zero_add,act_scale]
    have h := L.eqn x hx i
    rw [eq_sub_of_add_eq' h]
    by_cases e : i = j <;> simp [unit,e] <;> ring

end
end SharpPeriods.Transport
