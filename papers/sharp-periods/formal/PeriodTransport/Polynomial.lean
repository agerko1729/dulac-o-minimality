module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import PeriodConnection.Coefficients
public import PeriodTransport.Local

@[expose] public section

/-!
# The coefficient criterion for unit lifts

Continuous coefficients through a common degree bound give joint
continuity of the field and of its spatial divergence. Each unit
lift represents the addition of a constant to one label.
-/

namespace SharpPeriods.Transport

open Set MeasureTheory Filter MvPolynomial Connection
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Real derivatives of the polynomial labels
-/

section Polynomial

variable {m d q : ℕ}

def ev (f : Poly m) (x : Space m) := eval x f

def evs (b : Fin q → Poly m) : Labels m q := fun i => ev (b i)

def labels (m d q : ℕ) (i : Fin q) (z : Coeffs m d q × Space m) := eval z.2 (poly z.1 i)

theorem labels_smooth (i : Fin q) : ContDiff ℝ 1 (labels m d q i) := by
  unfold labels
  simp only [poly,map_sum,eval_monomial,Finsupp.prod]
  fun_prop

theorem ev_smooth (p : Poly m) : ContDiff ℝ 1 (ev p) := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : Space m => a))
  | add p r hp hr => simpa only [map_add] using hp.add hr
  | mul_X p i hp => simpa only [map_mul,eval_X] using hp.mul (contDiff_apply ℝ (fun _ : Fin m => ℝ) i)

theorem dir_ev (i : Fin m) (p : Poly m) (x : Space m) :
    dir i (ev p) x = eval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have he : ev (C a : Poly m) = fun _ => a := funext fun _ => eval_C _
    simp [he,dir]
  | add p r hp hr =>
    have he : ev (p+r) = fun y => ev p y + ev r y := funext fun y => map_add _ _ _
    rw [he,map_add,map_add,← hp,← hr]
    unfold dir
    rw [fderiv_fun_add ((ev_smooth p).differentiable one_ne_zero x) ((ev_smooth r).differentiable one_ne_zero x)]
    simp
  | mul_X p j hp =>
    have he : ev (p*X j) = fun y => ev p y * y j := by funext y; simp [ev]
    have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).hasFDerivAt (x := x)
    change HasFDerivAt (fun y : Space m => y j) _ x at hd
    rw [he,pderiv_mul,map_add,map_mul,map_mul,eval_X,← hp]
    unfold dir
    rw [fderiv_fun_mul ((ev_smooth p).differentiable one_ne_zero x) hd.differentiableAt,hd.fderiv]
    by_cases h : j = i
    · subst j; simp [ev,add_comm,mul_comm]
    · simp [ev,pderiv_X_of_ne h,h,mul_comm]

def paramLinear (x : Space m) (i : Fin q) : Coeffs m d q →ₗ[ℝ] ℝ where
  toFun s := labels m d q i (s,x)
  map_add' s t := by
    simp [labels,poly,map_sum,eval_monomial,Finset.sum_add_distrib]
  map_smul' c t := by
    simp [labels,poly,map_sum,eval_monomial,Finset.mul_sum,mul_assoc]

theorem labels_variation (s v : Coeffs m d q) :
    variation (labels m d q) s v = evs (poly v) := by
  funext i x
  have hd := ds_hasFDerivAt (labels_smooth i) s x
  let L := (paramLinear (d := d) x i).toContinuousLinearMap
  have hL : HasFDerivAt (fun t => labels m d q i (t,x)) L s := L.hasFDerivAt
  unfold variation
  rw [hd.unique hL]
  rfl

theorem variation_smooth (v : Coeffs m d q) (i : Fin q) :
    ContDiff ℝ 1 (fun y : Coeffs m d q × Space m => variation (labels m d q) y.1 v i y.2) := by
  simp_rw [labels_variation]
  exact (ev_smooth (poly v i)).comp contDiff_snd

def drift (b : Fin m → Poly m) (c : Fin q → Poly m) :=
  (∑ k, pderiv k (b k)) - C (1/2) * ∑ i, c i

def operator (b : Fin m → Poly m) (c : Fin q → Poly m) (f : Poly m) :=
  (∑ k, b k * pderiv k f) + f * drift b c

theorem drift_eq (b : Fin m → Poly m) (c : Fin q → Poly m) :
    ev (drift b c) = potential (evs b) (evs c) := by
  funext x
  simp [potential,divg,evs,dir_ev,drift,ev]

theorem operator_eq (b : Fin m → Poly m) (c : Fin q → Poly m) (f : Poly m) :
    ev (operator b c f) = transport (evs b) (evs c) (ev f) 0 := by
  funext x
  simp only [transport,Pi.zero_apply,zero_add,act_sum,dir_ev,← drift_eq]
  simp [ev,evs,operator]

def Equations (p v : Fin q → Poly m) (b : Fin m → Poly m) (c : Fin q → Poly m) : Prop :=
  ∀ i, v i + ∑ k, b k * pderiv k (p i) = c i * p i

def Equations.lift {p v : Fin q → Poly m} {b : Fin m → Poly m} {c : Fin q → Poly m}
    (h : Equations p v b c) (K : Set (Space m)) : Lift K (evs p) (evs v) where
  b := evs b
  c := evs c
  smooth k := ev_smooth (b k)
  cont i := (ev_smooth (c i)).continuous
  eqn x _ i := by
    rw [act_sum]
    simpa only [evs,dir_ev,ev,map_add,map_sum,map_mul] using congrArg (eval x) (h i)

end Polynomial

/-!
## The coefficient criterion for unit lifts
-/

section Coefficients

variable {m d q : ℕ}

def ContinuousPoly {T : Type*} [TopologicalSpace T] (U : Set T) (p : T → Poly m) : Prop :=
  ∃ D : ℕ, (∀ s ∈ U, (p s).totalDegree ≤ D) ∧
    ∀ a : Power m D, ContinuousOn (fun s => (p s).coeff a.val) U

theorem ContinuousPoly.joint {T : Type*} [TopologicalSpace T] {U : Set T} {p : T → Poly m}
    (h : ContinuousPoly U p) (K : Set (Space m)) :
    ContinuousOn (fun y : T × Space m => eval y.2 (p y.1)) (U ×ˢ K) ∧
      ∀ k, ContinuousOn (fun y : T × Space m => dir k (ev (p y.1)) y.2) (U ×ˢ K) := by
  obtain ⟨D,hd,hc⟩ := h
  let z (s : T) : Coeffs m D 1 := coefficients D fun _ => p s
  let A := labels m D 1 0
  have hA : ContDiff ℝ 1 A := labels_smooth _
  have he s (hs : s ∈ U) : slice A (z s) = ev (p s) := by
    unfold slice A labels
    simp only [z,poly_rep _ (fun _ => hd s hs)]
    rfl
  have hz : ContinuousOn z U :=
    continuousOn_pi.mpr fun _ => continuousOn_pi.mpr fun a => hc a
  have hj : ContinuousOn (fun y : T × Space m => (z y.1,y.2)) (U ×ˢ K) :=
    (hz.comp continuous_fst.continuousOn (fun _ hh => hh.1)).prodMk continuous_snd.continuousOn
  constructor
  · exact (hA.continuous.comp_continuousOn hj).congr (fun y hy => congrFun (he _ hy.1).symm y.2)
  intro k
  have hh : Continuous (fun a : Coeffs m D 1 × Space m => fderiv ℝ A a (0,Pi.single k 1)) :=
    (hA.continuous_fderiv one_ne_zero).clm_apply continuous_const
  apply (hh.comp_continuousOn hj).congr
  intro y hy
  change dir k (ev (p y.1)) y.2 = fderiv ℝ A (z y.1,y.2) (0,Pi.single k 1)
  rw [← he _ hy.1,dir,slice_derivative hA]

def oneLabel (m : ℕ) (j : Fin q) (i : Fin q) : Poly m := if i = j then 1 else 0

theorem evs_oneLabel (j : Fin q) : evs (oneLabel m j) = unit m j := by
  funext i x
  simp [evs,ev,oneLabel,unit,apply_ite]

def PolyUnits (U : Set (Coeffs m d q)) : Prop :=
  ∀ j, ∃ (b : Coeffs m d q → Fin m → Poly m) (c : Coeffs m d q → Fin q → Poly m),
    (∀ k, ContinuousPoly U (fun s => b s k)) ∧
    (∀ i, ContinuousPoly U (fun s => c s i)) ∧
    ∀ s ∈ U, Equations (poly s) (oneLabel m j) (b s) (c s)

theorem PolyUnits.units {U : Set (Coeffs m d q)} (h : PolyUnits U) (K : Set (Space m)) :
    Units K (labels m d q) U := by
  intro j
  obtain ⟨b,c,hb,hc,he⟩ := h j
  refine ⟨{ b := fun s => evs (b s), c := fun s => evs (c s)
            smooth := fun s _ k => ev_smooth (b s k)
            cont := fun s _ i => (ev_smooth (c s i)).continuous
            bJoint := fun k => ((hb k).joint K).1
            cJoint := fun i => ((hc i).joint K).1
            divJoint := continuousOn_finsetSum _ (fun k _ => ((hb k).joint K).2 k)
            eqn := ?_ }⟩
  intro s hs x hx i
  rw [← evs_oneLabel]
  exact ((he s hs).lift K).eqn x hx i

end Coefficients

end
end SharpPeriods.Transport
