module

public import PeriodGeometry.ResidueSheets

@[expose] public section

/-!
# Moving a generating loop to a general boundary point

On the logarithmic cover a transverse line may start at
any ordinary point. Translation by a full turn still
acts by the same normalized monodromy matrix. Only the
single transverse frame equation is needed on that line.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Metric Matrix SharpLN.LN SharpPeriods.Exponential
open SharpPeriods.Boxes SharpPeriods.Boxes.Cover
open scoped Topology

namespace SharpPeriods.Horizontal

variable {n s r l : ℕ} (S : System n s r 16) (i : Fin s)

structure Transversal (l : ℕ) where
  center : Space n
  axis : center (Fin.castLE S.axes i) = 0
  rows : Space n → Rect l r
  recover : Space n → Rect r l
  left : Space n → Mat l
  analytic : ∀ a b, AnalyticAt ℂ (fun z => left z a b) center
  valid : ∀ᶠ z in 𝓝 center, z (Fin.castLE S.axes i) ≠ 0 →
    z ∈ regularDisc n s 16 ∧ (∀ a b, AnalyticAt ℂ (fun y => rows y a b) z) ∧ recover z * rows z = 1 ∧
    md s (Fin.castLE S.axes i) rows z + rows z * S.left (Fin.castLE S.axes i) z = left z * rows z

namespace Transversal

variable {S i} (F : Transversal S i l)

abbrev index (_ : Transversal S i l) := Fin.castLE S.axes i

def atPoint (t : ℂ) := Function.update F.center F.index t

theorem at_zero : F.atPoint 0 = F.center := by rw [atPoint,← F.axis,Function.update_eq_self]

def Valid (z : Space n) : Prop :=
  z ∈ regularDisc n s 16 ∧ (∀ a b, AnalyticAt ℂ (fun y => F.rows y a b) z) ∧
    F.recover z * F.rows z = 1 ∧ md s F.index F.rows z + F.rows z * S.left F.index z = F.left z * F.rows z

structure Scale where
  k : ℂ
  nonzero : k ≠ 0
  bound : ℕ
  valid : ∀ t : ℂ, ‖t‖ < 16 → t ≠ 0 → F.Valid (F.atPoint (k*t))
  bounded : ∀ t : ℂ, ‖t‖ < 16 → ∀ a b, ‖F.left (F.atPoint (k*t)) a b‖ ≤ bound

theorem scale_exists : Nonempty F.Scale := by
  let B := Finset.univ.sup fun p : Fin l × Fin l => ⌈‖F.left F.center p.1 p.2‖⌉₊ + 1
  have hb : ∀ᶠ z in 𝓝 F.center, ∀ a b, ‖F.left z a b‖ ≤ B := by
    simp only [eventually_all]
    intro a b
    have hz : ⌈‖F.left F.center a b‖⌉₊ + 1 ≤ B :=
      Finset.le_sup (f := fun p : Fin l × Fin l => ⌈‖F.left F.center p.1 p.2‖⌉₊ + 1) (Finset.mem_univ (a,b))
    have h' : ‖F.left F.center a b‖ < B := (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_of_succ_le hz)
    exact ((F.analytic a b).continuousAt.norm.eventually_lt continuousAt_const h').mono fun _ z => z.le
  have hc : Tendsto F.atPoint (𝓝 0) (𝓝 F.center) := by
    rw [← F.at_zero]
    exact (hasDerivAt_update _ _ _).continuousAt
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp (hc.eventually (F.valid.and hb))
  let k : ℂ := (R/16 : ℝ)
  have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
  have hv (t : ℂ) (ht : ‖t‖ < 16) : k*t ∈ ball 0 R := by
    rw [mem_ball_zero_iff,norm_mul,show ‖k‖ = R/16 by simp [k,abs_of_pos hR]]
    linarith [mul_lt_mul_of_pos_left ht hR]
  refine ⟨⟨k,hk,B,fun t ht hn => (h (hv t ht)).1 ?_,fun t ht => (h (hv t ht)).2⟩⟩
  rw [atPoint,Function.update_self]
  exact mul_ne_zero hk hn

namespace Scale

variable {F} (T : F.Scale)

def base (z : Space 1) := F.atPoint (T.k*z 0)

theorem base_zero : T.base 0 = F.center := by simp [base,F.at_zero]

theorem base_analytic (z : Space 1) : AnalyticAt ℂ T.base z := by
  apply AnalyticAt.pi
  intro j
  by_cases hj : j = F.index
  · subst j
    simp only [base,atPoint,Function.update_self]
    exact analyticAt_const.mul (Horizontal.proj_analytic 0 _)
  · simp only [base,atPoint,Function.update_of_ne hj]
    exact analyticAt_const

def initial := principal s (F.atPoint T.k)

def line (w : Space 1) := Function.update T.initial F.index (T.initial F.index + w 0)

theorem line_analytic (w : Space 1) : AnalyticAt ℂ T.line w := by
  apply AnalyticAt.pi
  intro j
  by_cases hj : j = F.index
  · subst j
    simp only [line,Function.update_self]
    exact analyticAt_const.add (Horizontal.proj_analytic 0 _)
  · simp only [line,Function.update_of_ne hj]
    exact analyticAt_const

theorem proj_line (w : Space 1) : proj s (T.line w) = T.base (proj 1 w) := by
  have hr : F.atPoint T.k ∈ regular n s := by
    have hv := (T.valid 1 (by norm_num) one_ne_zero).1.2
    rwa [mul_one] at hv
  have he : proj s T.initial = F.atPoint T.k := proj_principal hr
  have hi : F.index.val < s := i.isLt
  have hj : Complex.exp (T.initial F.index) = T.k := by
    simpa [proj,hi,atPoint] using congrFun he F.index
  rw [line,proj_update,he]
  simp [base,atPoint,Complex.exp_add,hj,proj,Function.update_idem]

theorem on_line {w : Space 1} (hw : w ∈ domain 1 1 16) : F.Valid (proj s (T.line w)) := by
  rw [T.proj_line]
  exact T.valid _ (hw 0) (proj_regular 1 w 0 (by omega))

theorem circuit_line (w : Space 1) : T.line (w+circuit le_rfl 0) = T.line w + circuit S.axes i := by
  funext j
  by_cases h : j = Fin.castLE S.axes i
  · subst j; simp [line,index,circuit,add_assoc]
  · simp [line,index,h,circuit]

end Scale

end Transversal

end SharpPeriods.Horizontal

end

/-!
## Quasi-unipotence at any transverse logarithmic frame

Multiply the normalized solution by the transverse
frame and restrict it along a translated logarithmic
line. Its right action is the original monodromy.
The one-variable indicial calculation reads its
spectrum from the limiting coefficient.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Metric Matrix Module SharpLN.LN SharpPeriods.Exponential
open SharpPeriods.Boxes SharpPeriods.Boxes.Cover
open scoped Topology

namespace SharpPeriods.Horizontal.Transversal

variable {n s r l : ℕ} {S : System n s r 16} {i : Fin s} (F : Transversal S i l)

def value (w : Space n) := F.rows (proj s w) * S.normalized w

theorem value_analytic {w : Space n} (h : F.Valid (proj s w)) (a : Fin l) (b : Fin r) :
    AnalyticAt ℂ (fun y => F.value y a b) w := by
  simp only [value,Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    ((h.2.1 _ _).comp (Cover.proj_analytic s w)).mul (S.normalized_spec.1 k b w h.1.1)

theorem value_rank {w : Space n} (h : F.Valid (proj s w)) : Function.Injective (F.value w).mulVec := by
  have hn := Matrix.mulVec_injective_iff_isUnit.mpr (S.connection.invertible S.normalized_spec w h.1.1)
  have he : F.recover (proj s w) * F.value w = S.normalized w := by
    rw [value,← Matrix.mul_assoc,h.2.2.1,Matrix.one_mul]
  intro a b he'
  apply hn
  simpa only [mulVec_mulVec,he] using congrArg (fun v => F.recover (proj s w) *ᵥ v) he'

theorem equation {w : Space n} (h : F.Valid (proj s w)) (a : Fin l) (b : Fin r) :
    HasDerivAt (fun u => F.value (Function.update w F.index u) a b)
      ((F.left (proj s w) * F.value w) a b) (w F.index) := by
  let j := F.index
  have hd (k : Fin r) := (proj_deriv (h.2.1 a k).differentiableAt j).mul
    (slice_deriv (S.normalized_spec.1 k b w h.1.1).differentiableAt j)
  have hh := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hd k
  simp only [Function.update_eq_self,Finset.sum_add_distrib] at hh
  have he : md s j F.rows (proj s w) * S.normalized w + F.rows (proj s w) * dm j S.normalized w =
      F.left (proj s w) * F.value w := by
    rw [S.normalized_spec.2.1 w h.1.1,← Matrix.mul_assoc,← Matrix.add_mul]
    change (md s j F.rows (proj s w) + F.rows (proj s w) * S.left j (proj s w)) * S.normalized w = _
    rw [h.2.2.2,Matrix.mul_assoc]
    rfl
  rw [← he]
  exact hh

namespace Scale

variable {F} (T : F.Scale)

def solution : MonodromySolution 1 1 l r 16 where
  axes := le_rfl
  left _ z := F.left (T.base z)
  monodromy _ := S.monodromy i
  value w := F.value (T.line w)
  analytic w hw a b := (F.value_analytic (T.on_line hw) a b).comp (T.line_analytic _)
  eqn w hw j a b := by
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    let f := fun t : ℂ => T.initial F.index + t
    have he : T.line w F.index = f (w 0) := Function.update_self ..
    have hd := F.equation (T.on_line hw) a b
    rw [he] at hd
    have hh := (hd.comp (w 0) ((hasDerivAt_id' (w 0)).const_add (T.initial F.index))).deriv
    rw [mul_one,T.proj_line] at hh
    simpa only [Function.comp_def,line,f,Function.update_self,Function.update_idem] using hh
  generator w hw j := by
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [T.circuit_line,value,proj_circuit,S.generator _ (T.on_line hw).1.1,value,Matrix.mul_assoc]

theorem scalar_coefficient (z : Space 1) : Transverse.coefficient 0 T.solution z = F.left (T.base z) := by
  have he : Transverse.base le_rfl (0 : Fin 1) z = z := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    simp [Transverse.base,hj]
  change F.left (T.base (Transverse.base le_rfl 0 z)) = _
  rw [he]

include T in
theorem eigenvalue {b : ℂ} (hb : (endo (S.monodromy i)).HasEigenvalue b) :
    ∃ u, (endo (F.left F.center)).HasEigenvalue u ∧ Complex.exp (turn*u) = b := by
  obtain ⟨v,hv,hn⟩ := hb.exists_hasEigenvector
  have he : T.solution.monodromy 0 *ᵥ v = b • v := End.mem_eigenspace_iff.mp hv
  have hne : b ≠ 0 := by
    intro h
    apply hn
    apply Matrix.mulVec_injective_iff_isUnit.mpr (S.monodromy_unit i)
    rw [mulVec_zero,show S.monodromy i *ᵥ v = _ from he,h,zero_smul]
  let Y := Transverse.scalarLog 0 T.solution v b he hne
  let e := Transverse.exponent b
  have h₀ : (Y.value 0).col 0 ≠ 0 := by
    change T.solution.value (Transverse.line _ _ 0) *ᵥ v ≠ 0
    rw [Transverse.line_zero]
    intro h
    exact hn (F.value_rank (T.on_line (origin_mem (by norm_num))) (h.trans (mulVec_zero _).symm))
  have hC (j) (z) : Y.left j z = F.left (T.base z) := T.scalar_coefficient z
  have hB : Y.Bounds T.bound ⌈‖e‖⌉₊ := by
    constructor
    · intro j z hz a b
      rw [hC]
      exact T.bounded _ (hz 0) _ _
    · intro j a b
      have hh : b = a := Subsingleton.elim _ _
      change ‖(e • (1 : Mat 1)) a b‖ ≤ _
      simp only [hh,Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one]
      exact Nat.le_ceil _
  have ha (j k) : AnalyticAt ℂ (fun z => Y.left 0 z j k) 0 := by
    simp only [hC]
    exact (show AnalyticAt ℂ (fun x => F.left x j k) (T.base 0) by rw [T.base_zero]; exact F.analytic ..).comp
      (T.base_analytic _)
  obtain ⟨t,ht⟩ := Transverse.scalar_indicial Y (a := e) rfl hB ha h₀
  rw [hC,T.base_zero] at ht
  refine ⟨e+t,ht,Eq.trans ?_ (Transverse.exp_exponent hne)⟩
  exact Complex.exp_eq_exp_iff_exists_int.mpr ⟨t,by unfold turn; ring⟩

end Scale

theorem quasi (h : RationalSpectrum (F.left F.center)) : QuasiUnipotent (S.monodromy i) := by
  obtain ⟨T⟩ := F.scale_exists
  refine quasi_of_roots fun b hb => ?_
  obtain ⟨u,hu,rfl⟩ := T.eigenvalue hb
  obtain ⟨q,rfl⟩ := h _ hu
  exact rational_phase q

end SharpPeriods.Horizontal.Transversal