module

public import Mathlib.Analysis.Analytic.Uniqueness
public import PeriodAlteration.Division
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Monomials and coordinate division at the origin
-/

namespace SharpPeriods.Alteration

open Set Filter Metric
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Cancellation of nonzero analytic germs
-/

section Germs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g h : E → ℂ} {x : E}

def Null (f : E → ℂ) (x : E) : Prop := ∀ᶠ y in 𝓝 x, f y = 0

omit [NormedSpace ℂ E] in
theorem Null.value (hf : Null f x) : f x = 0 :=
  (show ∀ᶠ t in 𝓝 x, f t = 0 from hf).self_of_nhds

theorem nonzero_near (hf : AnalyticAt ℂ f x) (hn : ¬ Null f x) : ∀ᶠ y in 𝓝 x, ¬ Null f y := by
  let _ := NormedSpace.restrictScalars ℝ ℂ E
  obtain ⟨r,hr,hA⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have hB : AnalyticOnNhd ℂ f (ball x r) := hA
  filter_upwards [ball_mem_nhds x hr] with y hy h
  apply hn
  have he := hB.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => (0 : ℂ))
    analyticOnNhd_const (convex_ball _ _).isPreconnected hy h
  exact eventually_of_mem (ball_mem_nhds x hr) he

theorem null_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (he : Null (fun y => f y * g y) x) : Null f x ∨ Null g x := by
  by_cases h : Null f x
  · exact Or.inl h
  right
  filter_upwards [nonzero_near hf h,hg.eventually_analyticAt,he.eventually_nhds] with y hy ha hq
  by_contra hn
  apply hy
  filter_upwards [hq,ha.continuousAt.eventually_ne hn] with t ht hne
  exact (mul_eq_zero.mp ht).resolve_right hne

theorem cancel_germ (hf : Regular f x) (hg : Regular g x) (hh : Regular h x)
    (hn : ¬ Null h x) (he : ∀ᶠ y in 𝓝 x, h y * f y = h y * g y) :
    f =ᶠ[𝓝 x] g := by
  have hz : Null (fun y => h y * (f y - g y)) x := by
    filter_upwards [he] with y hy
    rw [mul_sub,hy,sub_self]
  have ha := (null_mul hh.analytic (hf.sub hg).analytic hz).resolve_left hn
  exact ha.mono fun _ hy => sub_eq_zero.mp hy

theorem nonzero_mul (hf : Regular f x) (hg : Regular g x)
    (hn : ¬ Null f x) (hm : ¬ Null g x) : ¬ Null (fun y => f y * g y) x :=
  fun h => (null_mul hf.analytic hg.analytic h).elim hn hm

omit [NormedSpace ℂ E] in
theorem nonzero_of_value (hf : f x ≠ 0) : ¬ Null f x := fun h => hf h.value

theorem nonzero_prod {ι : Type*} (s : Finset ι) {a : ι → E → ℂ}
    (ha : ∀ i ∈ s, Regular (a i) x) (hn : ∀ i ∈ s, ¬ Null (a i) x) :
    ¬ Null (fun y => ∏ i ∈ s, a i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => apply nonzero_of_value; simp
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    have hh := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    exact nonzero_mul (ha i (Finset.mem_insert_self ..)) (Regular.prod s hh)
      (hn i (Finset.mem_insert_self ..)) (ih hh fun j hj => hn j (Finset.mem_insert_of_mem hj))

theorem nonzero_poly {n : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) (z : Space n) :
    ¬ Null (fun x => MvPolynomial.eval x P) z := by
  intro h
  apply hP
  have ha : AnalyticOnNhd ℂ (fun x => MvPolynomial.eval x P) univ := fun t _ => (PolyMap.mv P).analytic t
  have he := ha.eq_of_eventuallyEq (g := fun _ => (0 : ℂ)) analyticOnNhd_const h
  exact MvPolynomial.funext fun x => by simpa using congrFun he x

end Germs

/-!
## Monomials and coordinate division at the origin
-/

section Monomial

abbrev Exp (n : ℕ) := Fin n → ℕ

variable {n : ℕ}

def mon (a : Exp n) (x : Space n) : ℂ := ∏ i, x i ^ a i

def axis (i : Fin n) (x : Space n) := x i

def wipe (i : Fin n) (x : Space n) : Space n := Function.update x i 0

@[simp] theorem wipe_zero (i : Fin n) : wipe i 0 = 0 := by ext j; simp [wipe,Function.update_apply]

@[simp] theorem axis_wipe (i : Fin n) (x : Space n) : axis i (wipe i x) = 0 :=
  Function.update_self _ _ _

theorem axis_poly (i : Fin n) : PolyMap (axis i) :=
  .linear (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i)

theorem axis_nonzero (i : Fin n) : ¬ Null (axis i) 0 := by
  simpa [axis,Null] using nonzero_poly (MvPolynomial.X_ne_zero (R := ℂ) i) (0 : Space n)

theorem wipe_delta (i : Fin n) (x : Space n) : x - wipe i x = axis i x • Pi.single i 1 := by
  ext j
  by_cases h : j = i <;> simp [h,wipe,axis]

theorem wipe_poly (i : Fin n) : PolyMap (wipe i) := by
  have he : wipe i = fun x => x - axis i x • Pi.single i 1 :=
    funext fun x => eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp (wipe_delta i x)).symm
  rw [he]
  exact PolyMap.identity.sub ((axis_poly i).smul (.const _))

theorem wipe_cont (i : Fin n) : Tendsto (wipe i) (𝓝 0) (𝓝 0) := by
  simpa using ((wipe_poly i).analytic 0).continuousAt.tendsto

variable {f g : Space n → ℂ}

theorem Regular.wiped (hf : Regular f 0) (i : Fin n) : Regular (fun x => f (wipe i x)) 0 := by
  have hi : Regular f (wipe i 0) := by simpa
  exact hi.pre (wipe_poly i)

theorem Regular.divide_axis (hf : Regular f 0) (i : Fin n) (hz : Null (fun x => f (wipe i x)) 0) :
    ∃ g, Regular g 0 ∧ ∀ᶠ x in 𝓝 0, f x = x i * g x := by
  obtain ⟨b,hb,he⟩ := hf.extract ((wipe_poly i).regular 0) (wipe_zero i) (wipe_delta i)
  refine ⟨b,hb,?_⟩
  filter_upwards [he,hz] with x hx hx'
  simpa [hx',axis] using hx

@[simp] theorem mon_zero (x : Space n) : mon 0 x = 1 := by simp [mon]

theorem mon_add (a b : Exp n) (x : Space n) : mon (a+b) x = mon a x * mon b x := by
  simp [mon,pow_add,Finset.prod_mul_distrib]

theorem mon_single (i : Fin n) (x : Space n) : mon (Pi.single i 1) x = x i := by
  simp [mon,Pi.single_apply,pow_ite]

theorem mon_pow (a : Exp n) (k : ℕ) (x : Space n) :
    mon (fun i => a i * k) x = mon a x ^ k := by
  simp [mon,pow_mul,Finset.prod_pow]

theorem mon_regular (a : Exp n) (x : Space n) : Regular (mon a) x :=
  Regular.prod _ fun i _ => ((axis_poly i).regular x).pow _

theorem mon_nonzero (a : Exp n) : ¬ Null (mon a) 0 := by
  intro h
  have ha : AnalyticOnNhd ℂ (mon a) univ := fun t _ => (mon_regular a t).analytic
  have he := ha.eq_of_eventuallyEq (g := fun _ => (0 : ℂ)) analyticOnNhd_const h
  have hh := congrFun he 1
  simp [mon] at hh

theorem mon_wipe {a : Exp n} {i : Fin n} (h : a i = 0) (x : Space n) :
    mon a (wipe i x) = mon a x := by
  apply Finset.prod_congr rfl
  intro j _
  by_cases he : j = i <;> simp [wipe,he,h]

theorem mon_vanish {a : Exp n} {i : Fin n} (h : a i ≠ 0) {x : Space n} (hx : x i = 0) :
    mon a x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hx,zero_pow h])

def Normal (f : Space n → ℂ) : Prop :=
  ∃ (a : Exp n) (u : Space n → ℂ), Regular u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ x in 𝓝 0, f x = mon a x * u x

theorem Normal.unit (hf : Regular f 0) (h : f 0 ≠ 0) : Normal f :=
  ⟨0,f,hf,h,.of_forall fun x => by simp⟩

theorem Normal.congr (hf : Normal f) (he : f =ᶠ[𝓝 0] g) : Normal g := by
  obtain ⟨a,u,hu,hn,hf⟩ := hf
  exact ⟨a,u,hu,hn,he.and hf |>.mono fun _ h => h.1.symm.trans h.2⟩

theorem Normal.monomial (a : Exp n) : Normal (mon a) :=
  ⟨a,fun _ => 1,Regular.const _ _,one_ne_zero,.of_forall fun _ => (mul_one _).symm⟩

theorem Normal.mul (hf : Normal f) (hg : Normal g) : Normal (fun t => f t * g t) := by
  obtain ⟨a,u,hu,hn,hf⟩ := hf
  obtain ⟨b,v,hv,hm,hg⟩ := hg
  refine ⟨a+b,_,hu.mul hv,mul_ne_zero hn hm,?_⟩
  filter_upwards [hf,hg] with x hx hy
  simp only [hx,hy,mon_add]
  ring

end Monomial

end
end SharpPeriods.Alteration
