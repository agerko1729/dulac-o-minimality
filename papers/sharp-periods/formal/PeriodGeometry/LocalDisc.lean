module

public import PeriodGeometry.Selection
public import PeriodGeometry.Lifted

@[expose] public section

/-!
# Local polydiscs on a nonsingular affine chart

The first coordinates of a square polynomial map are the local
parameters. Its remaining coordinates cut out the chart. Each
point admits a ball of unique inversion, a positive scale and
a permutation putting the vanishing parameters first. The
inverse is defined on a larger polydisc than the one used for
coefficient bounds.
-/

noncomputable section

set_option autoImplicit false

open Set Metric Filter Matrix SharpLN.LN SharpPeriods.Boxes MvPolynomial
open scoped Topology ContDiff

namespace SharpPeriods.AlgebraicChart

variable {m n a : ℕ}

theorem inverse_window {F : Space m → Space m} {p : Space m}
    (hp : AnalyticAt ℂ F p) (hi : Function.Injective (fderiv ℂ F p))
    {V : Set (Space m)} (hv : V ∈ 𝓝 p) :
    ∃ R t : ℝ, 0 < R ∧ 0 < t ∧ ball p R ⊆ V ∧
      ∀ w ∈ ball (F p) t, ∃! y, y ∈ ball p R ∧ F y = w := by
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℂ F p).toLinearMap hi).toContinuousLinearEquiv
  have he : (e : Space m →L[ℂ] Space m) = fderiv ℂ F p := by ext; rfl
  have hf : HasFDerivAt F (e : Space m →L[ℂ] Space m) p := by
    rw [he]; exact hp.differentiableAt.hasFDerivAt
  have hc : ContDiffAt ℂ ω F p := hp.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let g := hc.localInverse hf hn
  have hl : ∀ᶠ y in 𝓝 p, g (F y) = y := (hc.hasStrictFDerivAt' hf hn).eventually_left_inverse
  have hr : ∀ᶠ w in 𝓝 (F p), F (g w) = w := (hc.hasStrictFDerivAt' hf hn).eventually_right_inverse
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hv hl)
  have hball : ball p R ∈ 𝓝 (g (F p)) := by
    rw [hl.self_of_nhds]
    exact ball_mem_nhds _ hR
  have hsmall := (hc.to_localInverse hf hn).continuousAt hball
  obtain ⟨t,ht,htsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hsmall hr)
  refine ⟨R,t,hR,ht,fun _ h => (hsub h).1,fun w hw => ⟨g w,htsub hw,?_⟩⟩
  rintro y ⟨hy,rfl⟩
  exact (hsub hy).2.symm

theorem order_axes (u : Space n) :
    ∃ s ≤ n, ∃ e : Equiv.Perm (Fin n), ∀ i, (e i).val < s ↔ u i = 0 := by
  classical
  let P := fun i => u i = 0
  let A := {i // P i}
  let B := {i // ¬ P i}
  let a := Fintype.card A
  let b := Fintype.card B
  let l : Fin n ≃ A ⊕ B := (Equiv.sumCompl P).symm
  let g : A ⊕ B ≃ Fin (a+b) :=
    ((Fintype.equivFin A).sumCongr (Fintype.equivFin B)).trans finSumFinEquiv
  have he : a+b = n := by simpa using (Fintype.card_congr (l.trans g)).symm
  let e := (l.trans g).trans (finCongr he)
  refine ⟨a,by omega,e,fun i => ?_⟩
  change (g (l i)).val < a ↔ P i
  by_cases h : P i
  · rw [show l i = Sum.inl ⟨i,h⟩ from Equiv.sumCompl_symm_apply_of_pos h]
    exact iff_of_true (Fintype.equivFin A ⟨i,h⟩).isLt h
  · rw [show l i = Sum.inr ⟨i,h⟩ from Equiv.sumCompl_symm_apply_of_neg h]
    apply iff_of_false _ h
    change ¬ a + (Fintype.equivFin B ⟨i,h⟩).val < a
    omega

structure Affine (n a : ℕ) where
  eqs : Fin (n+a) → CPoly (n+a)
  domain : Set (Space (n+a))
  isOpen : IsOpen domain
  nonsingular : ∀ p ∈ domain, IsUnit (matrix eqs p)

namespace Affine

variable (A : Affine n a)

def u (x : Space (n+a)) : Space n := fun i => evaluate A.eqs x (i.castAdd a)

def part : Set (Space (n+a)) :=
  {x | x ∈ A.domain ∧ ∀ i : Fin a, evaluate A.eqs x (i.natAdd n) = 0}

def good : Set (Space (n+a)) := {x | x ∈ A.part ∧ ∀ i, A.u x i ≠ 0}

theorem u_continuous (i : Fin n) : Continuous (fun x => A.u x i) :=
  continuous_iff_continuousAt.mpr fun x => (eval_analytic _ x).continuousAt

def targets (p : Space (n+a)) (ρ : ℝ) (e : Equiv.Perm (Fin n)) : Fin (n+a) → CPoly n :=
  Fin.append (fun i => C (A.u p i) + C (ρ : ℂ) * X (e i)) 0

theorem targets_first (p ρ e z) (i : Fin n) :
    evaluate (A.targets p ρ e) z (i.castAdd a) = A.u p i + (ρ : ℂ) * z (e i) := by
  simp [evaluate,targets]

theorem targets_last (p ρ e z) (i : Fin a) : evaluate (A.targets p ρ e) z (i.natAdd n) = 0 := by
  simp [evaluate,targets]

structure Disc where
  center : Space (n+a)
  inside : center ∈ A.part
  R : ℝ
  ρ : ℝ
  radius : 0 < R
  scale : 0 < ρ
  s : ℕ
  axes : s ≤ n
  order : Equiv.Perm (Fin n)
  first : ∀ i, (order i).val < s ↔ A.u center i = 0
  sub : ball center R ⊆ A.domain
  safe : ∀ y ∈ ball center R, ∀ i, A.u center i ≠ 0 → A.u y i ≠ 0
  select : ∀ z ∈ polydisc n 32, ∃! x, x ∈ ball center R ∧
    evaluate A.eqs x = evaluate (A.targets center ρ order) z

theorem disc_exists {p : Space (n+a)} (hp : p ∈ A.part) : ∃ D : A.Disc, D.center = p := by
  obtain ⟨s,hs,e,he⟩ := order_axes (A.u p)
  have hv : ∀ᶠ y in 𝓝 p, ∀ i, A.u p i ≠ 0 → A.u y i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    by_cases h : A.u p i = 0
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · exact ((A.u_continuous i).continuousAt.eventually_ne h).mono (fun _ ht _ => ht)
  have hi : Function.Injective (fderiv ℂ (evaluate A.eqs) p) := by
    intro x y h
    apply Matrix.mulVec_injective_iff_isUnit.mpr (A.nonsingular _ hp.1)
    rwa [← evaluate_derivative,← evaluate_derivative]
  obtain ⟨R,t,hR,ht,hr,hwin⟩ := inverse_window (evaluate_analytic A.eqs p) hi
    (inter_mem (A.isOpen.mem_nhds hp.1) hv)
  let ρ := t / 32
  have hρ : 0 < ρ := by positivity
  refine ⟨⟨p,hp,R,ρ,hR,hρ,s,hs,e,he,fun _ hz => (hr hz).1,fun _ hz => (hr hz).2,?_⟩,rfl⟩
  intro z hz
  apply hwin
  rw [mem_ball,dist_pi_lt_iff ht]
  intro i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · rw [targets_first,dist_eq_norm]
    change ‖A.u p k + (ρ : ℂ) * z (e k) - A.u p k‖ < t
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
    exact (mul_lt_mul_of_pos_left (hz _) hρ).trans_eq (by unfold ρ; ring)
  · rw [targets_last,hp.2,dist_self]
    exact ht

namespace Disc

variable {A} (D : A.Disc)

def selector : Selector n (n+a) (polydisc n 32) := by
  classical
  let X := fun z => if h : z ∈ polydisc n 32 then (D.select z h).choose else D.center
  have hX (z) (hz : z ∈ polydisc n 32) : X z ∈ ball D.center D.R ∧
      evaluate A.eqs (X z) = evaluate (A.targets D.center D.ρ D.order) z := by
    simp only [X,dite_eq_left hz]
    exact (D.select z hz).choose_spec.1
  exact ⟨Cover.disc_open,Prod.snd ⁻¹' ball D.center D.R,isOpen_ball.preimage continuous_snd,
    A.eqs,A.targets D.center D.ρ D.order,X,fun z hz => (hX z hz).1,fun z hz => (hX z hz).2,
    fun z hz y hy he => (D.select z hz).unique ⟨hy,he⟩ (hX z hz),
    fun z hz => A.nonsingular _ (D.sub (hX z hz).1)⟩

def lift := D.selector.value

theorem within {z : Space n} (hz : z ∈ polydisc n 32) : D.lift z ∈ ball D.center D.R :=
  D.selector.within z hz

theorem equation {z : Space n} (hz : z ∈ polydisc n 32) :
    evaluate A.eqs (D.lift z) = evaluate (A.targets D.center D.ρ D.order) z := D.selector.equation z hz

theorem coord {z : Space n} (hz : z ∈ polydisc n 32) (i : Fin n) :
    A.u (D.lift z) i = A.u D.center i + (D.ρ : ℂ) * z (D.order i) := by
  rw [u,D.equation hz,targets_first]

theorem into {z : Space n} (hz : z ∈ polydisc n 32) : D.lift z ∈ A.part :=
  ⟨D.sub (D.within hz),fun i => by rw [D.equation hz,targets_last]⟩

theorem into_good {z : Space n} (hz : z ∈ Horizontal.regularDisc n D.s 32) : D.lift z ∈ A.good := by
  refine ⟨D.into hz.1,fun i => ?_⟩
  by_cases h : A.u D.center i = 0
  · rw [D.coord hz.1,h,zero_add]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr D.scale.ne') (hz.2 _ ((D.first i).mpr h))
  · exact D.safe _ (D.within hz.1) i h

end Disc

end Affine

end SharpPeriods.AlgebraicChart

end

/-!
## Inner images and the finite selection on a compact part

The image contains a relatively open neighborhood of its
center in the affine chart. Points off the divisor invert
to regular points of the inner polydisc.
-/

noncomputable section

set_option autoImplicit false

open Set Metric Matrix SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal MvPolynomial

namespace SharpPeriods.AlgebraicChart.Affine

variable {n a : ℕ} {A : Affine n a}

namespace Disc

variable (D : A.Disc)

def coordinate (x : Space (n+a)) (i : Fin n) : ℂ :=
  (A.u x (D.order.symm i) - A.u D.center (D.order.symm i)) / D.ρ

theorem scale_ne : (D.ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.scale.ne'

theorem continuous_coordinate : Continuous D.coordinate :=
  continuous_pi fun _ => ((A.u_continuous _).sub continuous_const).div_const _

def inner := ball D.center D.R ∩ D.coordinate ⁻¹' polydisc n 1

theorem inner_open : IsOpen D.inner :=
  isOpen_ball.inter (Cover.disc_open.preimage D.continuous_coordinate)

theorem center_inner : D.center ∈ D.inner :=
  ⟨mem_ball_self D.radius,fun i => by simp [coordinate]⟩

theorem coordinate_regular {x : Space (n+a)} (hx : x ∈ A.good) :
    D.coordinate x ∈ Cover.regular n D.s := by
  intro i hi
  have he : A.u D.center (D.order.symm i) = 0 :=
    (D.first _).mp (by simpa using hi)
  rw [coordinate,he,sub_zero]
  exact div_ne_zero (hx.2 _) D.scale_ne

theorem lift_coordinate {x : Space (n+a)} (hx : x ∈ A.part) (hi : x ∈ D.inner) :
    D.lift (D.coordinate x) = x := by
  have hz : D.coordinate x ∈ polydisc n 32 := fun i => (hi.2 i).trans (by norm_num)
  apply Eq.symm
  refine D.selector.unique _ hz _ hi.1 ?_
  change evaluate A.eqs x = evaluate (A.targets D.center D.ρ D.order) (D.coordinate x)
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · rw [targets_first,coordinate,Equiv.symm_apply_apply,mul_div_cancel₀ _ D.scale_ne]
    change A.u x k = _
    abel
  · rw [targets_last,hx.2]

theorem represents {x : Space (n+a)} (hx : x ∈ A.good) (hi : x ∈ D.inner) :
    ∃ z ∈ regularDisc n D.s 1, D.lift z = x :=
  ⟨D.coordinate x,⟨hi.2,D.coordinate_regular hx⟩,D.lift_coordinate hx.1 hi⟩

end Disc

theorem compact_cover {K : Set (Space (n+a))} (hK : IsCompact K) (hsub : K ⊆ A.part) :
    ∃ T : Finset A.Disc, K ⊆ ⋃ D ∈ T, D.inner := by
  refine hK.elim_finite_subcover Disc.inner (fun D => D.inner_open) ?_
  intro x hx
  obtain ⟨D,rfl⟩ := A.disc_exists (hsub hx)
  exact mem_iUnion.mpr ⟨D,D.center_inner⟩

end SharpPeriods.AlgebraicChart.Affine

end

/-!
## Tangent fields in logarithmic coordinates

Changing to the disc multiplies an old logarithmic derivative
by one at a marked direction and by the scale divided by the
old parameter at an unmarked direction.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal MvPolynomial

namespace SharpPeriods.AlgebraicChart.Affine

variable {n a : ℕ} (A : Affine n a)

def tangent (i : Fin n) (x : Space (n+a)) :=
  (matrix A.eqs x)⁻¹ *ᵥ Pi.single (i.castAdd a) 1

def field (i : Fin n) (x : Space (n+a)) := A.u x i • A.tangent i x

def logDeriv (i : Fin n) (f : Space (n+a) → ℂ) (x : Space (n+a)) :=
  fderiv ℂ f x (A.field i x)

namespace Disc

variable {A} (D : A.Disc)

def factor (i : Fin n) (x : Space (n+a)) :=
  if (D.order i).val < D.s then (1 : ℂ) else (D.ρ : ℂ) / A.u x i

theorem factor_eq {z : Space n} (hz : z ∈ polydisc n 32) (i : Fin n) :
    D.factor i (D.lift z) * A.u (D.lift z) i = multiplier D.s (D.order i) z * D.ρ := by
  unfold factor multiplier
  by_cases h : (D.order i).val < D.s
  · rw [ite_eq_left h,ite_eq_left h,D.coord hz,(D.first i).mp h,zero_add,one_mul,mul_comm]
  · have hn := D.safe _ (D.within hz) i (mt (D.first i).mpr h)
    rw [ite_eq_right h,ite_eq_right h,div_mul_cancel₀ _ hn,one_mul]

theorem target_derivative (z : Space n) (i : Fin n) :
    (fun t => eval z (pderiv (D.order i) (A.targets D.center D.ρ D.order t))) =
      (D.ρ : ℂ) • (Pi.single (i.castAdd a) 1 : Space (n+a)) := by
  funext t
  refine Fin.addCases (fun k => ?_) (fun k => ?_) t
  · by_cases h : k = i
    · subst k; simp [targets]
    · have h₁ : D.order k ≠ D.order i := D.order.injective.ne h
      have h₂ : k.castAdd a ≠ i.castAdd a := (Fin.castAdd_injective n a).ne h
      simp [targets,pderiv_X_of_ne h₁,h₂]
  · have h : k.natAdd n ≠ i.castAdd a := by
      intro he
      have hh := congrArg Fin.val he
      simp only [Fin.val_natAdd,Fin.val_castAdd] at hh
      omega
    simp [targets,h]

theorem direction_lift {z : Space n} (hz : z ∈ polydisc n 32) (i : Fin n) :
    direction (D.order i) D.lift z = (D.ρ : ℂ) • A.tangent i (D.lift z) := by
  let M := matrix A.eqs (D.lift z)
  have he := D.selector.differential hz (D.order i)
  change M *ᵥ direction (D.order i) D.lift z =
    (fun t => eval z (pderiv (D.order i) (A.targets D.center D.ρ D.order t))) at he
  rw [D.target_derivative] at he
  have hu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp (D.selector.nonsingular _ hz)
  have hv := congrArg (fun v => M⁻¹ *ᵥ v) he
  rw [mulVec_mulVec,nonsing_inv_mul M hu,one_mulVec,mulVec_smul] at hv
  exact hv

theorem mixed_log {z : Space n} (hz : z ∈ polydisc n 32) {f : Space (n+a) → ℂ}
    (hf : DifferentiableAt ℂ f (D.lift z)) (i : Fin n) :
    mixed D.s (fun w => f (D.lift w)) z (D.order i) =
      D.factor i (D.lift z) * A.logDeriv i f (D.lift z) := by
  have hl : DifferentiableAt ℂ D.lift z := (D.selector.analytic _ hz).differentiableAt
  have hd : DifferentiableAt ℂ (fun w => f (D.lift w)) z := hf.comp z hl
  rw [mixed_direction hd,direction_pull hl hf,← differential,D.direction_lift hz,
    logDeriv,field,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← mul_assoc,D.factor_eq hz]

end Disc

end SharpPeriods.AlgebraicChart.Affine