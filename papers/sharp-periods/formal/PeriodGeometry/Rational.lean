module

public import PeriodGeometry.Size

@[expose] public section

/-!
# Adjoining rational functions to a holomorphic chain

For each quotient adjoin its value and the reciprocal of its
denominator. The derivatives are polynomial and satisfy bounds
calculated from the input rules and rational functions.
-/

noncomputable section

set_option autoImplicit false

open Set SharpLN.LN SharpLN.Polynomial SharpPeriods.Boxes SharpPeriods.Horizontal MvPolynomial

namespace SharpPeriods.AlgebraicChart

variable {n m b K T : ℕ} {U : Set (Space n)} {R : ℝ}

structure Fraction (m : ℕ) where
  num : CPoly m
  den : CPoly m

namespace Fraction

variable (p : Fraction m)

def value (x : Space m) := eval x p.num / eval x p.den

def regular (x : Space m) : Prop := eval x p.den ≠ 0

def small (K : ℕ) : Prop := Size p.num K ∧ Size p.den K

theorem analytic {x : Space m} (hx : p.regular x) : AnalyticAt ℂ p.value x :=
  (eval_analytic p.num x).div (eval_analytic p.den x) hx

def rename (f : Fin m → Fin n) : Fraction n :=
  ⟨MvPolynomial.rename f p.num,MvPolynomial.rename f p.den⟩

theorem value_rename (f : Fin m → Fin n) (x : Space n) :
    (p.rename f).value x = p.value (x ∘ f) := by simp [value,rename,eval_rename]

theorem small_rename (f : Fin m → Fin n) (hp : p.small K) : (p.rename f).small K :=
  ⟨hp.1.rename f,hp.2.rename f⟩

end Fraction

namespace Chain

variable (A : Chain n m U) (P : Fin b → Fraction m)

def along (p : CPoly m) (j : Fin n) : CPoly (n+m) :=
  ∑ i, A.rule i j * rename (Fin.natAdd n) (pderiv i p)

theorem along_eq (p : CPoly m) {x : Space n} (hx : x ∈ U) (j : Fin n) :
    direction j (fun y => eval (A.value y) p) x = eval (Fin.append x (A.value x)) (A.along p j) := by
  have he : Fin.append x (A.value x) ∘ Fin.natAdd n = A.value x := funext fun _ => Fin.append_right ..
  rw [direction_pull (A.analytic _ hx).differentiableAt (eval_analytic _ _).differentiableAt,along]
  simp only [map_sum,map_mul,eval_rename,he]
  apply Finset.sum_congr rfl
  intro i _
  rw [direction_eval,← direction_apply (A.analytic _ hx).differentiableAt,A.eqn x hx]

def alongCap (m K T : ℕ) := (m+1)*Size.product K (Size.diff T)

theorem along_size (hA : A.Small K) {p : CPoly m} (hp : Size p T) (j : Fin n) :
    Size (A.along p j) (alongCap m K T) :=
  Size.sum_fin fun i => (hA i j).mul ((hp.deriv i).rename _)

def Regular : Prop := ∀ x ∈ U, ∀ i, (P i).regular (A.value x)

def joined (x : Space n) : Space (m+(b+b)) :=
  Fin.append (A.value x)
    (Fin.append (fun i => (eval (A.value x) (P i).den)⁻¹) (fun i => (P i).value (A.value x)))

theorem joined_analytic (hp : A.Regular P) : AnalyticOnNhd ℂ (A.joined P) U := by
  intro x hx
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp only [joined,Fin.append_left]
    exact A.entry k hx
  · refine Fin.addCases (fun t => ?_) (fun t => ?_) k
    · simp only [joined,Fin.append_right,Fin.append_left]
      exact ((eval_analytic _ _).comp (A.analytic _ hx)).inv (hp _ hx _)
    · simp only [joined,Fin.append_right]
      exact ((P t).analytic (hp _ hx _)).comp (A.analytic _ hx)

def oldIndex (b : ℕ) : Fin (n+m) → Fin (n+(m+(b+b))) :=
  Fin.append (Fin.castAdd _) (fun i => (i.castAdd (b+b)).natAdd n)

def invIndex (i : Fin b) : Fin (m+(b+b)) := (i.castAdd b).natAdd m

def extIndex (i : Fin b) : Fin (m+(b+b)) := (i.natAdd b).natAdd m

def oldRule (p : CPoly (n+m)) : CPoly (n+(m+(b+b))) := rename (oldIndex b) p

def invVar (i : Fin b) : CPoly (n+(m+(b+b))) := X ((invIndex i).natAdd n)

def extVar (i : Fin b) : CPoly (n+(m+(b+b))) := X ((extIndex i).natAdd n)

def invRule (i : Fin b) (j : Fin n) : CPoly (n+(m+(b+b))) :=
  -(invVar i)^2 * oldRule (A.along (P i).den j)

def extRule (i : Fin b) (j : Fin n) : CPoly (n+(m+(b+b))) :=
  invVar i * (oldRule (A.along (P i).num j) - extVar i * oldRule (A.along (P i).den j))

def args (x : Space n) := Fin.append x (A.joined P x)

theorem eval_old (x : Space n) (p : CPoly (n+m)) :
    eval (A.args P x) (oldRule p) = eval (Fin.append x (A.value x)) p := by
  rw [oldRule,eval_rename]
  have he : A.args P x ∘ oldIndex b = Fin.append x (A.value x) := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
      simp only [args,joined,oldIndex,Function.comp_apply,Fin.append_left,Fin.append_right]
  rw [he]

theorem eval_inv (x : Space n) (i : Fin b) :
    eval (A.args P x) (invVar i) = (eval (A.value x) (P i).den)⁻¹ := by
  simp only [invVar,invIndex,args,eval_X,joined,Fin.append_right,Fin.append_left]

theorem eval_ext (x : Space n) (i : Fin b) :
    eval (A.args P x) (extVar i) = (P i).value (A.value x) := by
  simp only [extVar,extIndex,args,eval_X,joined,Fin.append_right]

theorem inv_eq (hp : A.Regular P) {x : Space n} (hx : x ∈ U) (i : Fin b) (j : Fin n) :
    direction j (fun y => (eval (A.value y) (P i).den)⁻¹) x = eval (A.args P x) (A.invRule P i j) := by
  let g := fun y => eval (A.value y) (P i).den
  have hg : DifferentiableAt ℂ g x := ((eval_analytic _ _).comp (A.analytic _ hx)).differentiableAt
  have hn : g x ≠ 0 := hp x hx i
  have hs := (slice_deriv hg j).inv (by simpa only [Function.update_eq_self] using hn)
  rw [Function.update_eq_self] at hs
  have hd := direction_eq_of_slice (hg.inv hn) j hs
  simp only [invRule,map_mul,map_pow,map_neg,eval_inv,eval_old,← A.along_eq _ hx]
  change direction j g⁻¹ x = -(g x)⁻¹ ^ 2 * direction j g x
  rw [hd,inv_pow]
  ring

theorem ext_eq (hp : A.Regular P) {x : Space n} (hx : x ∈ U) (i : Fin b) (j : Fin n) :
    direction j (fun y => (P i).value (A.value y)) x = eval (A.args P x) (A.extRule P i j) := by
  let f := fun y => eval (A.value y) (P i).num
  let g := fun y => eval (A.value y) (P i).den
  have hf : DifferentiableAt ℂ f x := ((eval_analytic _ _).comp (A.analytic _ hx)).differentiableAt
  have hg : DifferentiableAt ℂ g x := ((eval_analytic _ _).comp (A.analytic _ hx)).differentiableAt
  have hn : g x ≠ 0 := hp x hx i
  have hs := (slice_deriv hf j).div (slice_deriv hg j) (by simpa only [Function.update_eq_self] using hn)
  rw [Function.update_eq_self] at hs
  have hh : DifferentiableAt ℂ (f/g) x := (((P i).analytic hn).comp (A.analytic _ hx)).differentiableAt
  have hd := direction_eq_of_slice hh j hs
  simp only [extRule,map_mul,map_sub,eval_inv,eval_ext,eval_old,← A.along_eq _ hx]
  change direction j (f/g) x = (g x)⁻¹ * (direction j f x - (f x / g x)*direction j g x)
  rw [hd]
  field_simp

def extend (hp : A.Regular P) : Chain n (m+(b+b)) U where
  value := A.joined P
  analytic := A.joined_analytic P hp
  rule := Fin.append (fun i j => oldRule (A.rule i j)) (Fin.append (A.invRule P) (A.extRule P))
  eqn x hx i j := by
    change _ = eval (A.args P x) _
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simp only [joined,Fin.append_left,eval_old]; exact A.eqn x hx a j
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) a
      · simp only [joined,Fin.append_right,Fin.append_left]; exact A.inv_eq P hp hx k j
      · simp only [joined,Fin.append_right]; exact A.ext_eq P hp hx k j

theorem extend_value (hp : A.Regular P) (x : Space n) (i : Fin b) :
    (A.extend P hp).value x (extIndex i) = (P i).value (A.value x) := by
  simp only [extend,extIndex,joined,Fin.append_right]

def invCap (J : ℕ) := Size.product (Size.power 2 1) J

def extCap (J : ℕ) := Size.product 1 (J+Size.product 1 J)

def extendCap (m K T : ℕ) :=
  let J := alongCap m K T
  K + invCap J + extCap J

theorem extend_small (hp : A.Regular P) (hk : A.Small K) (ht : ∀ i, (P i).small T) :
    (A.extend P hp).Small (extendCap m K T) := by
  let J := alongCap m K T
  have hn (i j) : Size (oldRule (b := b) (A.along (P i).num j)) J :=
    (A.along_size hk (ht i).1 j).rename _
  have hd (i j) : Size (oldRule (b := b) (A.along (P i).den j)) J :=
    (A.along_size hk (ht i).2 j).rename _
  intro i j
  change Size _ (K + invCap J + extCap J)
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp only [extend,Fin.append_left]
    exact ((hk a j).rename _).mono (by omega)
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) a
    · simp only [extend,Fin.append_right,Fin.append_left]
      refine Size.mono (K := invCap J) ?_ (by omega)
      exact ((Size.var _).pow 2).neg.mul (hd k j)
    · simp only [extend,Fin.append_right]
      refine Size.mono (K := extCap J) ?_ (by omega)
      rw [extRule,sub_eq_add_neg]
      exact (Size.var _).mul ((hn k j).add ((Size.var _).mul (hd k j)).neg)

theorem extend_bounded (hp : A.Regular P) (hm : A.Bounded R K)
    (hb : ∀ x ∈ polydisc n R, ∀ i, ‖(eval (A.value x) (P i).den)⁻¹‖ ≤ T ∧ ‖(P i).value (A.value x)‖ ≤ T) :
    (A.extend P hp).Bounded R (K+T) := by
  intro x hx i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp only [extend,joined,Fin.append_left]
    exact (hm x hx a).trans (Nat.cast_le.mpr (Nat.le_add_right ..))
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) a
    · simp only [extend,joined,Fin.append_right,Fin.append_left]
      exact (hb x hx k).1.trans (Nat.cast_le.mpr (Nat.le_add_left ..))
    · simp only [extend,joined,Fin.append_right]
      exact (hb x hx k).2.trans (Nat.cast_le.mpr (Nat.le_add_left ..))

end Chain

end SharpPeriods.AlgebraicChart