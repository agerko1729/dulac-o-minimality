module

public import DulacOmin.LinearSaddle
public import DulacOmin.Unfolding
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-!
# The exponential from a single saddle-node transition

On the positive unit square, the change of abscissa
`x ↦ exp (1 - 1/x)` sends the trajectories of `(x², -y)` to the
linear saddle. It extends smoothly by zero across the vertical
axis. Its inverse is only required to be continuous there.

The horizontal-to-vertical first hit has this same exponential
as its ordinate. Even its restriction to an arbitrarily short
positive inlet interval defines the full exponential in the
first-order language of the ordered ring and the transition graph.
-/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface
namespace DulacOmin.SaddleNode
open Transport Transport.Model

abbrev field := Unfolding.field 0
abbrev inlet := LinearSaddle.inlet 1
abbrev outlet := LinearSaddle.outlet 1

def height (s : ℝ) := Real.exp 1 * expNegInvGlue s
def inverse (s : ℝ) := if s = 0 then 0 else (1 - Real.log s)⁻¹

theorem saddle : SaddleOrNode field 0 := by
  let f := ContinuousLinearMap.fst ℝ ℝ ℝ
  let g := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h : fderiv ℝ field 0 = (0 : Plane →L[ℝ] ℝ).prod (-g) := by
    have h := (f.hasFDerivAt.mul (f.hasFDerivAt.add_const 0)).prodMk (g.hasFDerivAt.neg (x := 0))
    unfold field Unfolding.field
    simpa [f, g] using h.fderiv
  refine ⟨Unfolding.analytic _ _ (mem_univ _), by simp [field, Unfolding.field],
    0, -1, (1, 0), (0, 1), by simp, by simp, by simp [h, g], by simp [h, g],
    .inr ⟨rfl, by norm_num, .of_forall ?_⟩⟩
  intro x hx
  simpa [field, Unfolding.field, Prod.ext_iff] using hx

variable {s t : ℝ} {x y : Plane}

theorem height_pos (hs : 0 < s) : height s = Real.exp (1 - 1 / s) := by
  simp [height, expNegInvGlue, hs.not_ge, sub_eq_add_neg, Real.exp_add]

@[simp] theorem height_zero : height 0 = 0 := by simp [height]
@[simp] theorem height_one : height 1 = 1 := by simp [height_pos zero_lt_one]
@[simp] theorem inverse_zero : inverse 0 = 0 := by simp [inverse]
@[simp] theorem inverse_one : inverse 1 = 1 := by simp [inverse]

private theorem smooth : ContDiff ℝ 1 height := contDiff_const.mul expNegInvGlue.contDiff

private theorem height_strict : StrictMonoOn height (Ici 0) := by
  intro x hx y _ h
  have hy := hx.trans_lt h
  rw [height_pos hy]
  rcases hx.eq_or_lt with rfl | hx
  · simpa using Real.exp_pos (1 - 1 / y)
  rw [height_pos hx, Real.exp_lt_exp]
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt hx h) _

private theorem height_mem (hs : s ∈ Icc 0 1) : height s ∈ Icc 0 1 := by
  have h := height_strict.monotoneOn
  exact ⟨height_zero ▸ h le_rfl hs.1 hs.1, height_one ▸ h hs.1 zero_le_one hs.2⟩

private theorem bound (hs : s ∈ Ioc 0 1) : 1 ≤ 1 - Real.log s := by
  linarith [Real.log_nonpos hs.1.le hs.2]

private theorem inverse_mem (hs : s ∈ Icc 0 1) : inverse s ∈ Icc 0 1 := by
  rcases hs.1.eq_or_lt with rfl | hp
  · simp
  have h := bound ⟨hp, hs.2⟩
  rw [inverse, ite_eq_right hp.ne']
  exact ⟨inv_nonneg.mpr (zero_le_one.trans h), (inv_le_one₀ (zero_lt_one.trans_le h)).2 h⟩

private theorem height_inverse (hs : s ∈ Icc 0 1) : height (inverse s) = s := by
  rcases hs.1.eq_or_lt with rfl | hp
  · simp
  have h := zero_lt_one.trans_le (bound ⟨hp, hs.2⟩)
  rw [inverse, ite_eq_right hp.ne', height_pos (inv_pos.mpr h)]
  simp [Real.exp_log hp]

private theorem inverse_height (hs : s ∈ Icc 0 1) : inverse (height s) = s :=
  height_strict.injOn (inverse_mem (height_mem hs)).1 hs.1 (height_inverse (height_mem hs))

private theorem inverse_cont : ContinuousOn inverse (Icc 0 1) := by
  let A := Icc (0 : ℝ) 1
  let e : A ≃ A := {
    toFun x := ⟨height x, height_mem x.2⟩
    invFun x := ⟨inverse x, inverse_mem x.2⟩
    left_inv x := Subtype.ext (inverse_height x.2)
    right_inv x := Subtype.ext (height_inverse x.2)
  }
  have h : Continuous e := (smooth.continuous.comp continuous_subtype_val).subtype_mk _
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp h.homeoOfEquivCompactToT2.symm.continuous)

def chart (x : Plane) : Plane := (inverse x.1, x.2)
def coord (x : Plane) : Plane := (height x.1, x.2)

private theorem coord_chart (hx : x ∈ quadrant) : coord (chart x) = x := by
  simp [coord, chart, height_inverse hx.1]

private theorem chart_coord (hx : x ∈ quadrant) : chart (coord x) = x := by
  simp [coord, chart, inverse_height hx.1]

private theorem coord_off (hx : x ∈ off) : coord x ∈ off := by
  refine ⟨⟨height_mem hx.1.1, hx.1.2⟩, fun h => hx.2 ?_⟩
  rw [← chart_coord hx.1, mem_singleton_iff.mp h]
  simp [chart]

private theorem chart_off (hx : x ∈ off) : chart x ∈ off := by
  refine ⟨⟨inverse_mem hx.1.1, hx.1.2⟩, fun h => hx.2 ?_⟩
  rw [← coord_chart hx.1, mem_singleton_iff.mp h]
  simp [coord]

private theorem image_off : chart '' off = off := by
  refine Subset.antisymm (image_subset_iff.mpr (fun _ h => chart_off h)) ?_
  exact fun x hx => ⟨coord x, coord_off hx, chart_coord hx.1⟩

private theorem forward {u : ℝ → ℝ} (hu : HasDerivAt u (u t * (u t + 0)) t)
    (hx : 0 ≤ u t) : HasDerivAt (height ∘ u) (height (u t)) t := by
  rcases hx.eq_or_lt with hz | hp
  · have h := (smooth.differentiable_one (u t)).hasDerivAt.comp t hu
    simpa only [← hz, zero_mul, mul_zero, height_zero] using h
  have he : height ∘ u =ᶠ[𝓝 t] fun s => Real.exp (1 - (u s)⁻¹) := by
    filter_upwards [hu.continuousAt.tendsto.eventually (eventually_gt_nhds hp)] with s hs
    simp only [Function.comp_apply, height_pos hs, one_div]
  refine ((((hu.inv hp.ne').const_sub 1).exp.congr_of_eventuallyEq he).congr_deriv ?_)
  rw [height_pos hp]
  simp only [one_div, add_zero, Pi.inv_apply]
  field_simp

private theorem backward {u : ℝ → ℝ} (hu : HasDerivAt u (u t) t)
    (hx : u t ∈ Ioc 0 1) : HasDerivAt (inverse ∘ u) (inverse (u t) * (inverse (u t) + 0)) t := by
  have hp := hx.1
  have hk := zero_lt_one.trans_le (bound hx)
  have he : inverse ∘ u =ᶠ[𝓝 t] fun s => (1 - Real.log (u s))⁻¹ := by
    filter_upwards [hu.continuousAt.tendsto.eventually (eventually_gt_nhds hp)] with s hs
    simp [inverse, hs.ne']
  refine ((((hu.log hp.ne').const_sub 1).inv hk.ne').congr_of_eventuallyEq he).congr_deriv ?_
  simp only [inverse, ite_eq_right hp.ne', add_zero]
  field_simp

private theorem linear (hx : x ∈ off) (hy : y ∈ off) :
    Runs (LinearSaddle.field 1) off x y ↔ Before x y := by
  have he : LinearSaddle.chart 1 1 1 = id := by ext z <;> simp [LinearSaddle.chart]
  have h := (LinearSaddle.sector zero_lt_one zero_lt_one zero_lt_one).leaves x hx y hy
  simpa only [LinearSaddle.sector, he, id_eq, image_id'] using h

local notation "X₀" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "Y₀" => ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem map_forward (h : Runs field off x y) :
    Runs (LinearSaddle.field 1) off (coord x) (coord y) := by
  obtain ⟨T, γ, ht, h₀, h₁, hγ⟩ := h
  refine ⟨T, coord ∘ γ, ht, congrArg _ h₀, congrArg _ h₁, fun t h => ?_⟩
  obtain ⟨hd, hm⟩ := hγ t h
  have h₁ := (X₀).hasFDerivAt.comp_hasDerivAt t hd
  have h₂ := (Y₀).hasFDerivAt.comp_hasDerivAt t hd
  refine ⟨((forward h₁ hm.1.1.1).prodMk h₂).congr_deriv ?_, coord_off hm⟩
  simp [LinearSaddle.field, coord, field, Unfolding.field]

private theorem map_backward (hx : x ∈ off) (hy : y ∈ off) (h : Before x y) :
    Runs field off (chart x) (chart y) := by
  obtain ⟨T, γ, ht, h₀, h₁, hγ⟩ := (linear hx hy).mpr h
  let f := fun t => (γ t).1
  have hd (t) (h : t ∈ Icc 0 T) : HasDerivAt f (f t) t := by
    have hd := (X₀).hasFDerivAt.comp_hasDerivAt t (hγ t h).1
    exact hd
  have hm : MonotoneOn f (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun t h => (hd t h).continuousAt.continuousWithinAt)
      (fun t h => (hd t (interior_subset h)).differentiableAt.differentiableWithinAt)
      (fun t h => (hd t (interior_subset h)).deriv.symm ▸ (hγ t (interior_subset h)).2.1.1.1)
  rcases h with ⟨hz, hz', _⟩ | ⟨hp, _, _⟩
  · have he (x : Plane) (hz : x.1 = 0) : chart x = x := by
      exact Prod.ext (by simp [chart, hz]) rfl
    rw [he x hz, he y hz']
    refine ⟨T, γ, ht, h₀, h₁, fun t h => ?_⟩
    have hu : f t ≤ f T := hm h (right_mem_Icc.mpr ht.le) h.2
    have hv : (γ t).1 = 0 := le_antisymm (by simpa [f, h₁, hz'] using hu) (hγ t h).2.1.1.1
    exact ⟨(hγ t h).1.congr_deriv (by simp [LinearSaddle.field, field, Unfolding.field, hv]), (hγ t h).2⟩
  refine ⟨T, chart ∘ γ, ht, congrArg _ h₀, congrArg _ h₁, fun t h => ?_⟩
  have hp' : 0 < f t := (show 0 < f 0 by simpa [f, h₀]).trans_le
    (hm (left_mem_Icc.mpr ht.le) h h.1)
  have hfst := backward (hd t h) ⟨hp', (hγ t h).2.1.1.2⟩
  have hsnd := (Y₀).hasFDerivAt.comp_hasDerivAt t (hγ t h).1
  refine ⟨(hfst.prodMk hsnd).congr_deriv ?_, chart_off (hγ t h).2⟩
  simp [LinearSaddle.field, chart, field, Unfolding.field, f]

def sector : Sector field 0 where
  chart := chart
  coord := coord
  cont := by
    exact (inverse_cont.comp continuousOn_fst (fun _ h => h.1)).prodMk continuousOn_snd
  inverse := by exact ((smooth.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
  left _ hx := by exact coord_chart hx
  center := by simp [chart]
  analytic := (Unfolding.analytic 0).mono (subset_univ _)
  leaves := by
    intro x hx y hy
    rw [image_off]
    refine ⟨fun h => (linear hx hy).mp ?_, map_backward hx hy⟩
    simpa only [coord_chart hx.1, coord_chart hy.1] using map_forward h

private theorem inside {x y : ℝ} (hx : x ∈ Ioc 0 1) (hy : y ∈ Ioc 0 1) :
    (x, y) ∈ sector.inside := by
  have h : (x, y) ∈ off := ⟨⟨Ioc_subset_Icc_self hx, Ioc_subset_Icc_self hy⟩,
    fun e => hx.1.ne' (congrArg Prod.fst e)⟩
  refine ⟨show (x, y) ∈ chart '' off from image_off.symm ▸ h, ?_⟩
  change 0 < height x * y
  rw [height_pos hx.1]
  exact mul_pos (Real.exp_pos _) hy.1

theorem gates : sector.Gates inlet outlet := by
  have hd : deriv outlet 0 = (0, 1) :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ))).deriv
  refine ⟨⟨1, ⟨zero_lt_one, le_rfl⟩, by simp [sector, chart, inlet, LinearSaddle.inlet]⟩,
    ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp [sector, chart, outlet, LinearSaddle.outlet]⟩,
    analyticAt_id.prod analyticAt_const, analyticAt_const.prod analyticAt_id, ?_, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact inside (Ioo_subset_Ioc_self hs) ⟨zero_lt_one, le_rfl⟩
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact inside ⟨zero_lt_one, le_rfl⟩ (Ioo_subset_Ioc_self hs)
  rw [hd]
  simp [det, field, Unfolding.field, outlet, LinearSaddle.outlet]

private theorem height_inner (hs : s ∈ Ioo 0 1) : height s ∈ Ioo 0 1 :=
  ⟨height_zero ▸ height_strict le_rfl hs.1.le hs.1,
    height_one ▸ height_strict hs.1.le zero_le_one hs.2⟩

private theorem passage (hs : s ∈ Ioo 0 1) :
    ∃ t γ, Arc field (inlet s) (outlet (height s)) t γ ∧
      MapsTo γ (Icc 0 t) sector.region ∧ ∀ u ∈ Ioo 0 t, γ u ∉ range outlet := by
  have h := height_inner hs
  have a : Runs field sector.region (inlet s) (outlet (height s)) := by
    apply (sector.runs (inside (Ioo_subset_Ioc_self hs) ⟨zero_lt_one, le_rfl⟩).1
      (inside ⟨zero_lt_one, le_rfl⟩ (Ioo_subset_Ioc_self h)).1).mpr
    change Before (height s, 1) (height 1, height s)
    rw [height_one]
    exact .inr ⟨h.1, h.2, by simp [level]⟩
  obtain ⟨t, γ, hγ, hm⟩ := sector.has_arc a
  refine ⟨t, γ, hγ, hm, ?_⟩
  rintro u hu ⟨z, hz⟩
  have hl := sector.before hγ hm (Ioo_subset_Icc_self hu) (right_mem_Icc.mpr hγ.pos.le) hu.2
  rw [← hz, hγ.finish] at hl
  simp [Before, sector, coord, outlet, LinearSaddle.outlet] at hl

theorem realizes : sector.Realizes inlet outlet height 1 1 := by
  have hhit (s) (hs : s ∈ Ioo 0 1) :
      (inlet s, outlet (height s)) ∈ firstHit field sector.region (outlet '' Ioo 0 1) := by
    obtain ⟨t, γ, hγ, hm, hn⟩ := passage hs
    exact ⟨⟨_, height_inner hs, rfl⟩, t, γ, hγ.pos, hγ.start, hγ.finish, fun u hu => ⟨(hγ.run _ hu).1, hm hu⟩,
      fun u hu h => hn u hu (image_subset_range _ _ h)⟩
  refine ⟨zero_lt_one, zero_lt_one, fun δ hδ => ?_⟩
  ext ⟨s, v⟩
  constructor
  · rintro ⟨⟨hs, _⟩, h⟩
    exact ⟨hs, congrArg Prod.snd
      (firstHit_unique sector.analytic (hhit _ (Ioo_subset_Ioo_right hδ.2 hs)) h)⟩
  rintro ⟨hs, e⟩
  change height s = v at e
  subst v
  have h := Ioo_subset_Ioo_right hδ.2 hs
  exact ⟨⟨hs, height_inner h⟩, hhit _ h⟩

theorem germ : height ∈ Named.elementaryGerms := by
  refine ⟨field, 0, inlet, outlet, saddle, gates.inAnalytic, gates.outAnalytic, ?_, gates.approaching,
    sector.chart, sector.cont, sector.inj, sector.center, univ, univ_mem, fun _ _ _ _ h => congrArg Prod.snd h, ?_⟩
  · simpa only [height_zero] using (smooth.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
  obtain ⟨t, γ, hγ, hm, hn⟩ := passage hs
  exact ⟨t, γ, hγ, fun u hu h => hn u hu (image_subset_range _ _ h), sector.orderedArc hγ hm⟩

private theorem height_analytic (hs : 0 < s) : AnalyticAt ℝ height s := by
  have h : AnalyticAt ℝ (fun x : ℝ => Real.exp (1 - 1 / x)) s :=
    (analyticAt_const.sub (analyticAt_const.div analyticAt_id hs.ne')).rexp'
  apply h.congr
  filter_upwards [eventually_gt_nhds hs] with u hu
  exact (height_pos hu).symm

variable {δ : ℝ}

def graph (δ : ℝ) := sectionGraph field sector.region (Ioo 0 δ) (Ioo 0 1) inlet outlet

/-- Every shortened physical graph is named, independent of all
radius choices in the first-order language. -/
theorem named (hδ : δ ∈ Ioc 0 1) (d : Named.elementaryGerms → ℝ) (e : Bool) (P : Named.Predicates) :
    ∃ R : (Named.language Named.elementaryGerms d e P).Relations 2, ∀ w : Fin 2 → ℝ,
      FirstOrder.Language.Structure.RelMap R w ↔ (w 0, w 1) ∈ graph δ := by
  let S : Named.Representative Named.elementaryGerms d :=
    ⟨⟨height, germ⟩, δ, hδ.1, .inr (fun _ h => height_analytic h.1), Ioo 0 δ, Subset.rfl, Ioo_subset_Icc_self⟩
  refine ⟨Named.Relations.transition S, fun w => ?_⟩
  rw [graph, realizes.2.2 δ hδ]
  change (w 0 ∈ Ioo 0 δ ∧ S.value (w 0) = w 1) ↔ w 0 ∈ Ioo 0 δ ∧ height (w 0) = w 1
  exact and_congr_right fun h => by simp [Named.Representative.value, S, h.1.ne']

theorem exponential (hδ : δ ∈ Ioc 0 1) (x z : ℝ) :
    z = Real.exp x ↔ ∃ s t y w : ℝ, (s, y) ∈ graph δ ∧ (t, w) ∈ graph δ ∧
      x * s * t + t = s ∧ y = z * w := by
  have he (s y : ℝ) (hs : s ∈ Ioo 0 δ) :
      Cone.FirstHit field (Cone.regular field univ) (Unfolding.outlet 1) (s, 1) (1, y) ↔ height s = y := by
    have h := Unfolding.first (μ := 0) (b := 1) (by simpa using hs.1) (hs.2.trans_le hδ.2) y
    simpa [field, Unfolding.height, height_pos hs.1, eq_comm] using h
  rw [graph, realizes.2.2 δ hδ, Unfolding.exponential zero_lt_one hδ.1 hδ.2]
  constructor
  · rintro ⟨s, hs, t, ht, y, w, hy, hw, hg, hz⟩
    exact ⟨s, t, y, w, ⟨hs, (he s y hs).mp hy⟩, ⟨ht, (he t w ht).mp hw⟩, eq_sub_iff_add_eq.mp hg, hz⟩
  rintro ⟨s, t, y, w, ⟨hs, hy⟩, ⟨ht, hw⟩, hg, hz⟩
  exact ⟨s, hs, t, ht, y, w, (he s y hs).mpr hy, (he t w ht).mpr hw, eq_sub_iff_add_eq.mpr hg, hz⟩

open FirstOrder.Language FirstOrder.Language.Structure

/-- A formula in two free variables, using addition, multiplication,
and the shortened transition predicate. All four other variables
are existentially quantified. -/
def expFormula {L : FirstOrder.Language} (A M : L.Functions 2) (R : L.Relations 2) :
    L.Formula (Fin 2) :=
  let x : L.Term (Fin 2 ⊕ Fin 4) := .var (.inl 0)
  let z : L.Term (Fin 2 ⊕ Fin 4) := .var (.inl 1)
  let s : L.Term (Fin 2 ⊕ Fin 4) := .var (.inr 0)
  let t : L.Term (Fin 2 ⊕ Fin 4) := .var (.inr 1)
  let y : L.Term (Fin 2 ⊕ Fin 4) := .var (.inr 2)
  let w : L.Term (Fin 2 ⊕ Fin 4) := .var (.inr 3)
  let φ := R.formula₂ s y ⊓ (R.formula₂ t w ⊓
    ((A.apply₂ (M.apply₂ (M.apply₂ x s) t) t).equal s ⊓ y.equal (M.apply₂ z w)))
  φ.iExs (Fin 4)

/-- The recovered graph is parameter-free even in a language
naming only addition, multiplication and this one graph. -/
theorem realize_expFormula {L : FirstOrder.Language} [L.Structure ℝ]
    (A M : L.Functions 2) (R : L.Relations 2)
    (hA : ∀ u : Fin 2 → ℝ, funMap A u = u 0 + u 1)
    (hM : ∀ u : Fin 2 → ℝ, funMap M u = u 0 * u 1)
    (hδ : δ ∈ Ioc 0 1) (hR : ∀ u : Fin 2 → ℝ, RelMap R u ↔ (u 0, u 1) ∈ graph δ)
    (u : Fin 2 → ℝ) : (expFormula A M R).Realize u ↔ u 1 = Real.exp (u 0) := by
  simp only [expFormula, Formula.realize_iExs, Formula.realize_inf, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_functions_apply₂, Term.realize_var, hA, hM, hR,
    Matrix.cons_val_zero, Matrix.cons_val_one, Sum.elim_inl, Sum.elim_inr]
  rw [exponential hδ]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v 0, v 1, v 2, v 3, hv⟩
  rintro ⟨s, t, y, w, h⟩
  exact ⟨![s, t, y, w], h⟩

/-- In particular, the smaller language in `physical_maps` defines
the unrestricted exponential, for any choice of germ radii. -/
theorem graph_language_defines_exp (d : Named.elementaryGerms → ℝ) :
    (∅ : Set ℝ).Definable (Named.language Named.elementaryGerms d false (fun _ => ∅))
      {u : Fin 2 → ℝ | u 1 = Real.exp (u 0)} := by
  let L := Named.language Named.elementaryGerms d false (fun _ => ∅)
  let A : L.Functions 2 := Named.Operations.add
  let M : L.Functions 2 := Named.Operations.mul
  have h : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  obtain ⟨R, hR⟩ := named h d false (fun _ => ∅)
  apply Set.empty_definable_iff.mpr
  refine ⟨expFormula A M R, Set.ext fun u => ?_⟩
  exact (realize_expFormula A M R (fun _ => rfl) (fun _ => rfl) h hR u).symm

end DulacOmin.SaddleNode
