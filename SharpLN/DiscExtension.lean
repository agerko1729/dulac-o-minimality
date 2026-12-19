module

public import SharpLN.RefinementCosts
public import SharpLN.FrameComposition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Adding a point or an ordinary disc

A point adds a zero chain entry and no source variables.
For a constant disc the added variable is scaled by the
modulus of the unscaled radius. Its multiplier has norm δ,
also when the radius is complex or very small.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.DiscExtension

noncomputable section

open Set MvPolynomial SharpLN.Polynomial Refinement

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → Axis} {k p n B f : ℕ}
  {δ h : ℝ} {C : LN.Cell n}

inductive Fiber where
  | point
  | disc (r : ℂ) (hr : r ≠ 0)

namespace Fiber

def target : Fiber → LN.Fiber n
  | .point => .point
  | .disc r _ => .disc r

def dim : Fiber → ℕ
  | .point => 0
  | .disc _ _ => 1

variable (F : Fiber)

abbrev Vars (ι : Type*) := Fin F.dim ⊕ ι

def axes (e : ι → Axis) : F.Vars ι → Axis := Sum.elim (fun _ => none) e

def tail : (F.Vars ι → ℂ) →L[ℂ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (.inr i)

def last : (F.Vars ι → ℂ) →L[ℂ] ℂ :=
  match F with
  | .point => 0
  | .disc r _ => (‖r‖ : ℂ) • ContinuousLinearMap.proj (.inl (0 : Fin 1))

def scale : ℂ := match F with | .point => 0 | .disc r _ => ‖r‖

def factor (δ : ℝ) : ℂ := match F with | .point => 0 | .disc r _ => δ * (‖r‖ : ℂ) / r

theorem factor_norm (hd : 0 < δ) (hd' : δ ≤ 1) : ‖F.factor δ‖ ≤ 1 := by
  cases F with
  | point => simp [factor]
  | disc r hr =>
    rw [factor, norm_div, norm_mul, Complex.norm_of_nonneg hd.le,
      Complex.norm_of_nonneg (norm_nonneg _), mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hr)]
    exact hd'

theorem factor_weight (hd : 0 < δ) (x : ℂ) :
    F.factor δ * ((F.target (n := n)).extend δ).weight x = F.scale := by
  cases F with
  | point => simp [factor, scale]
  | disc r hr =>
    have he : (δ : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [factor, scale, target, LN.Fiber.extend, LN.Fiber.weight]
    field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem separate {x y : F.Vars ι → ℂ} (ht : F.tail x = F.tail y) (hl : F.last x = F.last y) :
    x = y := by
  funext i
  rcases i with i | i
  · cases F with
    | point => exact i.elim0
    | disc r hr =>
      have hn : (‖r‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hr
      rw [Fin.eq_zero i]
      exact mul_left_cancel₀ hn hl
  · exact congrFun ht i

variable (U : FrameChart (product e) (Real.exp h) (C.extend δ).domain (C.extend δ).frame p k)

def map (z : F.Vars ι → ℂ) : LN.Space (n + 1) := Fin.snoc (U.map (F.tail z)) (F.last z)

theorem regular {z : F.Vars ι → ℂ} (hz : F.tail z ∈ (product e).P (Real.exp h))
    (hr : Function.Injective (fderiv ℂ U.map (F.tail z))) :
    Function.Injective (fderiv ℂ (F.map U) z) := by
  let Q := (fderiv ℂ U.map (F.tail z)).comp F.tail
  let L : (F.Vars ι → ℂ) →L[ℂ] LN.Space (n + 1) :=
    ContinuousLinearMap.pi (Fin.snoc (fun i => (ContinuousLinearMap.proj i).comp Q) F.last)
  have hd : HasFDerivAt (F.map U) L z := by
    apply hasFDerivAt_pi.mpr
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [map, Fin.snoc_last]
      exact F.last.hasFDerivAt
    · simp only [map, Fin.snoc_castSucc]
      exact (ContinuousLinearMap.proj i : LN.Space n →L[ℂ] ℂ).hasFDerivAt.comp z
        ((U.diff hz).hasFDerivAt.comp z F.tail.hasFDerivAt)
  have he (v) : L v = Fin.snoc (Q v) (F.last v) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;>
      simp only [L, ContinuousLinearMap.pi_apply, Fin.snoc_last, Fin.snoc_castSucc]
    rfl
  rw [hd.fderiv]
  intro x y h
  rw [he, he] at h
  apply F.separate
  · apply hr
    change Q x = Q y
    simpa using congrArg Fin.init h
  · simpa using congrFun h (Fin.last n)

omit [DecidableEq ι] in
theorem inside {u : ℝ} (hu : u < h) {z : F.Vars ι → ℂ} (hz : z ∈ (product (F.axes e)).P (Real.exp u)) :
    F.tail z ∈ (product e).P (Real.exp h) :=
  (product e).K_subset_P (Real.exp_lt_exp.mpr hu) ((product e).P_subset_K _
    ((buffer_iff _ _ _).mpr (fun i => (buffer_iff _ _ _).mp hz (.inr i))))

theorem into {u : ℝ} (hd : 0 < δ) (hu : u < h) (he : u ≤ -Real.log δ)
    {z : F.Vars ι → ℂ} (hz : z ∈ (product (F.axes e)).P (Real.exp u)) :
    F.map U z ∈ ((C.snoc F.target).extend δ).domain := by
  simp only [map, LN.Cell.extend, LN.Cell.domain, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
  refine ⟨U.into (F.inside hu hz), ?_⟩
  cases F with
  | point => rfl
  | disc r hr =>
    change ‖(‖r‖ : ℂ) * z (.inl (0 : Fin 1))‖ < ‖r / (δ : ℂ)‖
    rw [norm_mul, norm_div, Complex.norm_of_nonneg (norm_nonneg _), Complex.norm_of_nonneg hd.le,
      div_eq_mul_inv]
    apply mul_lt_mul_of_pos_left _ (norm_pos_iff.mpr hr)
    have h' := Real.exp_le_exp.mpr he
    rw [Real.exp_neg, Real.exp_log hd] at h'
    exact (hz.1 _).trans_le h'

def label (ι : Type*) [Fintype ι] := Fintype.equivFin (Option ι)

def component (z : F.Vars ι → ℂ) : Option ι → ℂ
  | none => F.last z
  | some i => F.tail z i

def slope : F.Vars ι → ℂ
  | .inl _ => F.scale
  | .inr _ => 0

abbrev PolyF := Poly (F.Vars ι) (Fintype.card (Option ι))

def rule (e : ι → Axis) (i : F.Vars ι) : Option ι → F.PolyF (ι := ι)
  | none => MvPolynomial.C (F.slope i)
  | some j => if i = .inr j then (product (F.axes e)).framePoly i else 0

theorem tailD (z : F.Vars ι → ℂ) (i : F.Vars ι) (j : ι) :
    (product (F.axes e)).D i (fun t => F.tail t j) z =
      if i = .inr j then (product e).frame (F.tail z) j else 0 := by
  have ht (v : F.Vars ι → ℂ) : F.tail v j = v (.inr j) := rfl
  by_cases h : i = .inr j
  · subst i
    simp [Product.D, ht, Product.frame, axes]
  · simp [Product.D, ht, h, Ne.symm h]

theorem lastD (z : F.Vars ι → ℂ) (i : F.Vars ι) :
    (product (F.axes e)).D i F.last z = F.slope i := by
  cases F with
  | point =>
    cases i with
    | inl j => exact j.elim0
    | inr j => simp [last, Product.D, slope]
  | disc r hr =>
    have ht (u : (Fiber.disc r hr).Vars ι → ℂ) : (Fiber.disc r hr).last u =
        (‖r‖ : ℂ) * u (.inl (0 : Fin 1)) := rfl
    cases i with
    | inl j =>
      rw [Fin.eq_zero j]
      simp [Product.D, ht, axes, slope, scale]
      exact fun h => Bool.noConfusion h
    | inr j => simp [Product.D, ht, slope]

variable {u : ℝ}

structure Budget (F : Fiber) (ι : Type*) [Fintype ι] (δ h u : ℝ) (B : ℕ) : Prop where
  margin : 0 < u
  upper : u < h
  bound : u ≤ -Real.log δ
  pos : 0 < δ
  lt_one : δ ≤ 1
  buffer : Real.exp u ≤ 2
  gap : 1 / (Real.exp u - 1) ≤ B
  size : 2 ≤ B
  dim : Fintype.card ι + 1 ≤ B
  value : 2 * ‖F.scale‖ ≤ B

variable (K : F.Budget ι δ h u B)

def chain (e : ι → Axis) : Chain (product (F.axes e)) (Real.exp u) (Fintype.card (Option ι)) B where
  format_ge := K.size
  dim_le := by
    have hd : F.dim ≤ 1 := by cases F <;> simp [dim]
    have ht := K.dim
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  length_le := by simpa using K.dim
  enlarged := Real.one_lt_exp_iff.mpr K.margin
  gap_le := K.gap
  val z j := F.component z ((label ι).symm j)
  rule i j := F.rule e i ((label ι).symm j)
  holomorphic z _ := by
    apply differentiableAt_pi.mpr
    intro j
    cases (label ι).symm j with
    | none => exact F.last.differentiableAt
    | some i => exact differentiableAt_apply _ _
  bounded z hz j := by
    cases (label ι).symm j with
    | none =>
      cases F with
      | point => simp [component, last]
      | disc r hr =>
        change ‖(‖r‖ : ℂ) * z (.inl (0 : Fin 1))‖ ≤ B
        rw [norm_mul, mul_comm]
        exact (mul_le_mul_of_nonneg_right ((hz.1 _).le.trans K.buffer) (norm_nonneg _)).trans K.value
    | some i => exact ((hz.1 _).le.trans K.buffer).trans (by exact_mod_cast K.size)
  degree_le i j := by
    cases (label ι).symm j with
    | none => simp [rule]
    | some a =>
      simp only [rule]
      split
      · exact ((product (F.axes e)).framePoly_degree i).trans (by have := K.size; omega)
      · simp
  norm_le i j := by
    cases (label ι).symm j with
    | none =>
      simp only [rule, norm₁_C]
      cases i with
      | inl => change ‖F.scale‖ ≤ B; linarith [norm_nonneg F.scale, K.value]
      | inr => simp [slope]
    | some a =>
      simp only [rule, Product.framePoly]
      have h₁ := K.size
      split_ifs <;> simp <;> omega
  ode z hz i j := by
    cases (label ι).symm j with
    | none =>
      simp only [rule, onGraph, eval_C, component]
      exact F.lastD z i
    | some a =>
      simp only [rule, component, tailD]
      by_cases ha : i = .inr a
      · subst i
        by_cases ht : (e a).isSome <;> simp [onGraph, Product.frame, Product.framePoly, axes, ht, tail]
      · simp [onGraph, ha]

def prior (e : ι → Axis) : FrameChart (product (F.axes e)) (Real.exp u) ((product e).P (Real.exp h))
    (product e).frame (Fintype.card (Option ι)) B where
  chain := F.chain K e
  map := F.tail
  coord i := label ι (some i)
  entry _ _ := by simp [chain, component]
  into _ hz := F.inside K.upper hz
  multiplier i j := if i = .inr j then 1 else 0
  degree_le _ _ := by split <;> simp
  norm_le _ _ := by split <;> simp; have := K.size; omega
  frame_eq z _ i j := by
    rw [tailD]
    by_cases hi : i = .inr j <;> simp [hi, onGraph]

def mult (δ : ℝ) : F.Vars ι → ℂ
  | .inl _ => F.factor δ
  | .inr _ => 0

include K in
theorem chart : ∃ T : FrameChart (product (F.axes e)) (Real.exp u)
    ((C.snoc F.target).extend δ).domain ((C.snoc F.target).extend δ).frame
    (Fintype.card (Option ι) + p) (FrameChart.format B k), T.map = F.map U := by
  let Y := (F.prior K e).thenMap U
  let q := Fin.castAdd p (label ι none)
  let r := fun i : F.Vars ι => (MvPolynomial.C (F.mult δ i) :
    Poly (F.Vars ι) (Fintype.card (Option ι) + p))
  have hy (z) : Y.map z = U.map (F.tail z) := rfl
  have hq (z) : Y.chain.val z q = F.last z := by
    simp [Y, prior, q, FrameChart.thenMap, FrameChart.pull, FrameChart.entries, chain, component]
  have hd (i) : (r i).totalDegree ≤ FrameChart.format B k := by simp [r]
  have hn (i) : norm₁ (r i) ≤ FrameChart.format B k := by
    rw [show r i = MvPolynomial.C _ from rfl, norm₁_C]
    have hh : (1 : ℝ) ≤ FrameChart.format B k := by
      exact_mod_cast (show 1 ≤ FrameChart.format B k by have := K.size; have := FrameChart.format_bounds B k; omega)
    cases i with | inl => exact (F.factor_norm K.pos K.lt_one).trans hh | inr => simp [mult]
  have hc (z) (hz : z ∈ (product (F.axes e)).P (Real.exp u)) :
      (F.target.extend δ).contains (Y.map z) (Y.chain.val z q) := by
    rw [hy, hq]
    simpa [map] using (F.into U K.pos K.upper K.bound hz).2
  have he (z) (hz : z ∈ (product (F.axes e)).P (Real.exp u)) (i : F.Vars ι) :
      (product (F.axes e)).D i (fun t => Y.chain.val t q) z =
        onGraph (r i) Y.chain.val z * ((F.target (n := n)).extend δ).weight (Y.chain.val z q) := by
    simp only [hq, lastD, r, onGraph, eval_C]
    cases i with
    | inl => exact (F.factor_weight K.pos _).symm
    | inr => simp [slope, mult]
  refine ⟨Y.snoc (F.target.extend δ) q r hd hn hc he, funext fun z => ?_⟩
  simp only [FrameChart.snoc, hy, hq, map]

def elementary (k : ℕ) := 3 * k + 3 + 2 * LN.outputBound k

theorem elementary_primrec : Primrec elementary :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .id) (.const _))
    (Primrec.nat_mul.comp (.const _) LN.outputBound_primrec)

def margin (h : ℝ) (k : ℕ) := min (h / 2) (1 / (2 * k))

include U in
theorem budget (hh : 0 < h) (hb : Real.exp h ≤ 2) (hi : 1 / h ≤ (k : ℝ))
    (hp : 0 < δ) (hl : δ < 1) (hg : 1 / (1 - δ) ≤ (k : ℝ))
    {c : ℕ} (hc : ((C.snoc F.target).extend δ).budget c) (he : c ≤ k) :
    F.Budget ι δ h (margin h k) (elementary k) ∧ 1 / margin h k ≤ (elementary k : ℝ) := by
  let u := margin h k
  have hk := U.chain.format_ge
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : 0 < u := by unfold u margin; positivity
  have h₁ : u < h := (min_le_left _ _).trans_lt (half_lt_self hh)
  have h₂ : 1 / (k : ℝ) ≤ 1 - δ := (div_le_iff₀ hk').mpr (by
    simpa [mul_comm] using (div_le_iff₀ (sub_pos.mpr hl)).mp hg)
  have h₃ : u ≤ 1 / (k : ℝ) := (min_le_right _ _).trans (one_div_le_one_div_of_le hk' (by linarith))
  have h₄ : 1 / u ≤ (elementary k : ℝ) := by
    have ht : 1 / u ≤ 2 * (k : ℝ) := by
      rcases (show u = h / 2 ∨ u = 1 / (2 * k) from min_choice _ _) with hy | hy
      · rw [hy, show 1 / (h / 2) = 2 * (1 / h) by ring]
        linarith
      · rw [hy, one_div_one_div]
    exact ht.trans (by exact_mod_cast (show 2 * k ≤ elementary k by unfold elementary; omega))
  refine ⟨⟨hu, h₁, by linarith [Real.log_le_sub_one_of_pos hp], hp, hl.le,
    (Real.exp_le_exp.mpr h₁.le).trans hb,
    (one_div_le_one_div_of_le hu (by linarith [Real.add_one_le_exp u])).trans h₄,
    by unfold elementary; omega, by have := U.chain.dim_le; unfold elementary; omega, ?_⟩, h₄⟩
  cases F with
  | point => simp [scale]
  | disc r hr =>
    have hz : (1 : ι → ℂ) ∈ (product e).K 1 := by
      exact ⟨fun _ => norm_one.le, fun i hi => ⟨one_ne_zero, by simpa using (product e).le_one i hi⟩⟩
    have ht := U.into ((product e).K_subset_P U.chain.enlarged hz)
    obtain ⟨_, c', t, _, hrad, hcost⟩ := hc
    have hs := LN.FunctionBudget.output_bound hrad (show t ≤ k by omega) ht
    change ‖r / (δ : ℂ)‖ ≤ LN.outputBound k at hs
    rw [norm_div, Complex.norm_of_nonneg hp.le] at hs
    have hr' : ‖r‖ ≤ LN.outputBound k := (le_div_self (norm_nonneg _) hp hl.le).trans hs
    simp only [scale, Complex.norm_of_nonneg (norm_nonneg _)]
    unfold elementary
    push_cast
    linarith

theorem lift {z : ι → ℂ} (hz : z ∈ (product e).K 1) {y : ℂ} (hy : F.target.contains (U.map z) y) :
    ∃ w ∈ (product (F.axes e)).K 1, F.map U w = Fin.snoc (U.map z) y ∧
      ((∀ i, realAt (e i) (z i)) → y.im = 0 → ∀ i, realAt (F.axes e i) (w i)) := by
  let v : ℂ := y / F.scale
  have hv : ‖v‖ ≤ 1 ∧ F.scale * v = y ∧ (y.im = 0 → v.im = 0) := by
    cases F with
    | point => simp [scale, v, show y = 0 from hy]
    | disc r hr =>
      have hn : (‖r‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hr
      refine ⟨?_, mul_div_cancel₀ _ hn, fun h => by simp [v, scale, Complex.div_im, h]⟩
      rw [show v = y / (‖r‖ : ℂ) from rfl, norm_div, Complex.norm_of_nonneg (norm_nonneg _),
        div_le_one (norm_pos_iff.mpr hr)]
      exact le_of_lt hy
  let w : F.Vars ι → ℂ := Sum.elim (fun _ => v) z
  have ht : F.tail w = z := rfl
  have hl : F.last w = y := by
    rw [← hv.2.1]
    cases F with | point => simp [last, scale] | disc => rfl
  refine ⟨w, (count_iff _ _).mpr ?_, by rw [map, ht, hl], ?_⟩
  · rintro (i | i)
    · exact ⟨hv.1, by simp [axes]⟩
    · exact (count_iff _ _).mp hz i
  · rintro hr h (i | i)
    · exact ⟨hv.2.2 h, by simp [axes]⟩
    · exact hr _

end Fiber

end

end SharpLN.Annular.DiscExtension
