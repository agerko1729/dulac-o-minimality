module

public import SharpLN.RectangleLine
public import SharpLN.ExpAlgebra

/-!
# Replacing the last exponential by a free real variable

Lifting an expression preserves its degree and its real
values on the crossing locus. The additional coordinate
is rescaled independently of the differential rules.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Rectangle

noncomputable section

open Set

variable {B r d : ℕ} {T : Rectangle B} (g : Fin (r+1) → T.states → ℝ)

def first (i : Fin r) := g i.castSucc ∘ T.base

def endValue := g (Fin.last r)

theorem first_test (hg : ∀ i, T.test B (g i)) (j : Fin r) :
    T.line.test (B+2) (first g j) := Output.mono (T.base_test (hg _)) (by omega)

def crossing (c : ℝ) := {z ∈ T.line.box | c * T.last z = Real.exp (endValue g (T.base z))}

variable {g} {f : T.states → ℝ} (c : ℝ)

theorem Algebra.lifted (hf : T.Algebra g d f) :
    ∃ h, T.line.Algebra (first g) d h ∧ EqOn h (f ∘ T.base) (crossing g c) := by
  induction hf with
  | base h => exact ⟨_, .base (T.base_test h), fun _ _ => rfl⟩
  | exp i =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ⟨_, .base (T.last_test c), fun _ h => h.2⟩
    · exact ⟨_, .exp j, fun _ _ => rfl⟩
  | mono _ h ih =>
    obtain ⟨a, ha, he⟩ := ih
    exact ⟨a, ha.mono h, he⟩
  | congr _ h ih =>
    obtain ⟨a, ha, he⟩ := ih
    exact ⟨a, ha, fun _ hx => (he hx).trans (h (T.base_box hx.1))⟩
  | add _ _ ih ih' =>
    obtain ⟨a, ha, he⟩ := ih
    obtain ⟨b, hb, he'⟩ := ih'
    exact ⟨_, ha.add hb, fun _ hx => congrArg₂ (· + ·) (he hx) (he' hx)⟩
  | mul _ _ ih ih' =>
    obtain ⟨a, ha, he⟩ := ih
    obtain ⟨b, hb, he'⟩ := ih'
    exact ⟨_, ha.mul hb, fun _ hx => congrArg₂ (· * ·) (he hx) (he' hx)⟩

variable (G : Fin (r+1) → T.states → ℝ)

def rise (x : T.states) := T.lift x (Real.exp (endValue G x) / c)

def ratio (z : T.line.states) := Real.exp (-endValue G (T.base z)) * (c * T.last z)

@[simp] theorem base_rise (x : T.states) : T.base (rise c G x) = x := T.base_lift _ _

theorem rise_mem (hc : 0 < c) {x : T.states} (hx : x ∈ T.box) (he : Real.exp (endValue G x) < c) :
    rise c G x ∈ crossing G c := by
  have ht : |Real.exp (endValue G x) / c| < 1 := by
    rw [abs_of_pos (div_pos (Real.exp_pos _) hc), div_lt_one hc]
    exact he
  exact ⟨T.lift_box hx ht, by rw [rise, base_lift, last_lift, mul_div_cancel₀ _ hc.ne']⟩

theorem ratio_one {z : T.line.states} (hz : z ∈ crossing G c) : ratio c G z = 1 := by
  rw [ratio, hz.2, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)]

variable (hg : ∀ i, T.test B (G i))

include hg in
theorem rise_diff {x : T.states} (hx : x ∈ T.box) : DifferentiableAt ℝ (rise c G) x := by
  have h := (test_diff (hg (Fin.last _)) hx).exp.mul_const c⁻¹
  exact T.splitting.symm.differentiableAt.comp x (differentiableAt_id.prodMk h)

include hg in
theorem ratio_diff {z : T.line.states} (hz : z ∈ T.line.box) : DifferentiableAt ℝ (ratio c G) z :=
  ((((test_diff (hg (Fin.last _)) (T.base_box hz)).comp _ T.base.differentiableAt).neg).exp).fun_mul
    (T.last.differentiableAt.const_mul c)

include hg in
theorem ratio_deriv {z : T.line.states} (hz : z ∈ T.line.box) (w : T.line.states) :
    fderiv ℝ (ratio c G) z w = Real.exp (-endValue G (T.base z)) *
      (c * T.last w - c * T.last z * fderiv ℝ (endValue G) (T.base z) (T.base w)) := by
  have he : DifferentiableAt ℝ (endValue G) (T.base z) := test_diff (hg (Fin.last _)) (T.base_box hz)
  have hd := (((he.hasFDerivAt.comp z T.base.hasFDerivAt).neg).exp).fun_mul (T.last.hasFDerivAt.const_mul c)
  have hh := DFunLike.congr_fun hd.fderiv w
  simp only [Function.comp_apply, Pi.neg_apply, add_apply, smul_apply, smul_eq_mul, neg_apply,
    ContinuousLinearMap.comp_apply] at hh
  unfold ratio
  rw [hh]
  ring

def augmented (F : T.line.states → T.states) (z : T.line.states) := (F z, ratio c G z)

include hg in
theorem augmented_injective (hc : 0 < c) {F : T.states → T.states} {H : T.line.states → T.states}
    (he : EqOn H (F ∘ T.base) (crossing G c)) {x : T.states} (hx : x ∈ T.box)
    (hval : Real.exp (endValue G x) < c) (hF : DifferentiableAt ℝ F x)
    (hH : DifferentiableAt ℝ H (rise c G x)) (hi : Function.Injective (fderiv ℝ F x)) :
    Function.Injective (fderiv ℝ (augmented c G H) (rise c G x)) := by
  let z := rise c G x
  let A := augmented c G H
  let L := fderiv ℝ A z
  let D := fderiv ℝ (rise c G) x
  have hz : z ∈ crossing G c := rise_mem c G hc hx hval
  have hr := (rise_diff c G hg hx).hasFDerivAt
  have ha := hH.hasFDerivAt.prodMk (ratio_diff c G hg hz.1).hasFDerivAt
  have hA : HasFDerivAt A L z := ha.differentiableAt.hasFDerivAt
  have heq : A ∘ rise c G =ᶠ[nhds x] fun y => (F y, (1 : ℝ)) := by
    have hcont : ContinuousAt (fun x => Real.exp (endValue G x)) x :=
      (test_diff (hg (Fin.last _)) hx).exp.continuousAt
    filter_upwards [(Morse.box_open _ _).mem_nhds hx, hcont.eventually_lt_const hval] with y hy hv
    have ht := rise_mem c G hc hy hv
    exact Prod.ext ((he ht).trans (congrArg F (base_rise c G y))) (ratio_one c G ht)
  have he' : T.base ∘ rise c G = id := funext (base_rise c G)
  have hd (v) : T.base (D v) = v := by
    have ht := (T.base.hasFDerivAt.comp x hr).fderiv
    rw [he', fderiv_id] at ht
    exact DFunLike.congr_fun ht.symm v
  have hl (v) : L (D v) = (fderiv ℝ F x v, 0) := by
    have ht := (hA.comp x hr).unique
      ((hF.hasFDerivAt.prodMk (hasFDerivAt_const (1 : ℝ) x)).congr_of_eventuallyEq heq)
    exact DFunLike.congr_fun ht v
  have hn (w : T.line.states) (h₁ : T.base w = 0) (h₂ : (L w).2 = 0) : w = 0 := by
    have hh : fderiv ℝ (ratio c G) z w = 0 := by
      rw [show L = _ from ha.fderiv] at h₂
      exact h₂
    rw [ratio_deriv c G hg hz.1 w, h₁, map_zero, mul_zero, sub_zero] at hh
    have he : T.last w = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
      (Real.exp_ne_zero _))).resolve_left hc.ne'
    apply T.splitting.injective
    rw [map_zero]
    exact Prod.ext h₁ he
  have hker (w) (hw : L w = 0) : w = 0 := by
    have ht : w = D (T.base w) := sub_eq_zero.mp (hn _
      (by rw [map_sub, hd, sub_self]) (by rw [map_sub, hw, hl]; simp))
    have he : fderiv ℝ F x (T.base w) = 0 := by
      rw [ht, hl] at hw
      exact congrArg Prod.fst hw
    have hbase : T.base w = 0 := hi (he.trans (map_zero _).symm)
    rw [ht, hbase, map_zero]
  intro v w hv
  exact sub_eq_zero.mp (hker _ (by rw [map_sub, hv, sub_self]))

end

end SharpLN.Annular.Rectangle
