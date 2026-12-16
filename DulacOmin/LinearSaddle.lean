module

public import DulacOmin.EndpointsTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-!
# The power-law transition of a linear saddle

For every positive ratio and every positive pair of section lengths we
construct an oriented sector. The chart raises one coordinate to a
real power and need not be differentiable on the outgoing axis. The
sections themselves are ordinary horizontal and vertical lines.
-/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface
namespace DulacOmin.LinearSaddle
open Transport Transport.Model

def field (r : ℝ) (p : Plane) : Plane := (p.1, -r * p.2)
def inlet (b s : ℝ) : Plane := (s, b)
def outlet (c y : ℝ) : Plane := (c, y)
def height (r b c s : ℝ) := b * (s / c) ^ r

variable {r b c s t : ℝ} {x y : Plane}

theorem analytic (r : ℝ) (x : Plane) : AnalyticAt ℝ (field r) x :=
  analyticAt_fst.prod (analyticAt_const.mul analyticAt_snd)

theorem saddle (hr : 0 < r) : SaddleOrNode (field r) 0 := by
  let A := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((-r) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have h : fderiv ℝ (field r) 0 = A := A.hasFDerivAt.fderiv
  refine ⟨analytic _ _, by simp [field], 1, -r, (1, 0), (0, 1), by simp, by simp, ?_, ?_,
    .inl ⟨zero_lt_one, neg_neg_of_pos hr⟩⟩ <;> simp [h, A]

private def flow (r : ℝ) (p : Plane) (t : ℝ) :=
  (p.1 * Real.exp t, p.2 * Real.exp (-r * t))

private theorem flow_deriv (r : ℝ) (x : Plane) (t : ℝ) :
    HasDerivAt (flow r x) (field r (flow r x t)) t := by
  have h := (((hasDerivAt_id' t).const_mul (-r)).exp.const_mul x.2)
  refine (((Real.hasDerivAt_exp t).const_mul x.1).prodMk h).congr_deriv ?_
  apply Prod.ext
  · rfl
  dsimp [field, flow]
  ring

private def model (x : Plane) (t : ℝ) := (x.1 * Real.exp t, x.2 / Real.exp t)

private theorem ordinate_pos (hx : x ∈ off) (h : x.1 = 0) : 0 < x.2 := by
  refine hx.1.2.1.lt_of_ne ?_
  intro e
  exact hx.2 (Prod.ext h e.symm)

private theorem ordered (hx : x ∈ off) (ht : 0 < t) : Before x (model x t) := by
  have h := Real.one_lt_exp_iff.mpr ht
  rcases hx.1.1.1.eq_or_lt with he | hp
  · exact .inl ⟨he.symm, by simp [model, ← he], div_lt_self (ordinate_pos hx he.symm) h⟩
  refine .inr ⟨hp, lt_mul_of_one_lt_right hp h, ?_⟩
  dsimp [level, model]
  field_simp

private theorem travel (hy : y ∈ off) (h : Before x y) :
    ∃ t > 0, model x t = y := by
  rcases h with ⟨h₁, h₂, h⟩ | ⟨h₁, h, h₂⟩
  · have hp := ordinate_pos hy h₂
    refine ⟨Real.log (x.2 / y.2), Real.log_pos ((one_lt_div hp).2 h), ?_⟩
    rw [model, Real.exp_log (div_pos (hp.trans h) hp)]
    refine Prod.ext (by simp [h₁, h₂]) ?_
    dsimp
    field_simp [(hp.trans h).ne']
  refine ⟨Real.log (y.1 / x.1), Real.log_pos ((one_lt_div h₁).2 h), ?_⟩
  rw [model, Real.exp_log (div_pos (h₁.trans h) h₁)]
  refine Prod.ext (mul_div_cancel₀ _ h₁.ne') ?_
  dsimp
  field_simp [(h₁.trans h).ne']
  simpa [level, mul_comm] using h₂

private theorem stays (hx : x ∈ off) (hy : model x t ∈ off) (hs : s ∈ Icc 0 t) :
    model x s ∈ off := by
  have h := Real.exp_pos s
  have h₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.2) hx.1.1.1
  have h₂ := div_le_self hx.1.2.1 (Real.one_le_exp_iff.mpr hs.1)
  refine ⟨⟨⟨mul_nonneg hx.1.1.1 h.le, h₁.trans hy.1.1.2⟩,
    ⟨div_nonneg hx.1.2.1 h.le, h₂.trans hx.1.2.2⟩⟩, ?_⟩
  simp only [mem_singleton_iff, model, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    mul_eq_zero, div_eq_zero_iff, h.ne', or_false]
  exact fun e => hx.2 (Prod.ext e.1 e.2)

def chart (r b c : ℝ) (x : Plane) : Plane := (c * x.1, b * x.2 ^ r)
def coord (r b c : ℝ) (x : Plane) : Plane := (x.1 / c, (x.2 / b) ^ r⁻¹)

variable (hr : 0 < r) (hb : 0 < b) (hc : 0 < c)

include hr hb hc in
private theorem coord_chart (hx : 0 ≤ x.2) : coord r b c (chart r b c x) = x := by
  simp [coord, chart, hb.ne', hc.ne', Real.rpow_rpow_inv hx hr.ne']

private theorem conjugacy (hx : 0 ≤ x.2) :
    flow r (chart r b c x) t = chart r b c (model x t) := by
  apply Prod.ext
  · exact mul_assoc ..
  dsimp [flow, chart, model]
  rw [div_eq_mul_inv, ← Real.exp_neg, Real.mul_rpow hx (Real.exp_pos _).le, ← Real.exp_mul,
    neg_mul_comm, mul_comm r, mul_assoc]

/-- The chart sends the unit model square to the physical rectangle. -/
def sector : Sector (field r) 0 where
  chart := chart r b c
  coord := coord r b c
  cont := ((continuous_const.mul continuous_fst).prodMk
    (continuous_const.mul ((Real.continuous_rpow_const hr.le).comp continuous_snd))).continuousOn
  inverse := ((continuous_fst.div_const _).prodMk
    ((Real.continuous_rpow_const (inv_nonneg.mpr hr.le)).comp
      (continuous_snd.div_const _))).continuousOn
  left _ hx := by exact coord_chart hr hb hc hx.2.1
  center := by simp [chart, Real.zero_rpow hr.ne']
  analytic _ _ := analytic _ _
  leaves := by
    intro x hx y hy
    constructor
    · rintro ⟨t, γ, ht, h₀, h₁, h⟩
      let p := chart r b c x
      have a : Arc (field r) p (chart r b c y) t γ :=
        ⟨ht, h₀, h₁, fun u hu => ⟨(h u hu).1, analytic _ _⟩⟩
      have g : Arc (field r) p (flow r p t) t (flow r p) :=
        ⟨ht, by simp [flow], rfl, fun _ _ => ⟨flow_deriv .., analytic _ _⟩⟩
      have he := congrArg (coord r b c) ((a.endpoint g).trans (conjugacy hx.1.2.1))
      rw [coord_chart hr hb hc hy.1.2.1, coord_chart hr hb hc
        (show 0 ≤ (model x t).2 from div_nonneg hx.1.2.1 (Real.exp_pos t).le)] at he
      rw [he]
      exact ordered hx ht
    intro h
    obtain ⟨t, ht, he⟩ := travel hy h
    refine ⟨t, flow r (chart r b c x), ht, by simp [flow], ?_, fun u hu => ?_⟩
    · rw [conjugacy hx.1.2.1, he]
    exact ⟨flow_deriv .., model x u, stays hx (he.symm ▸ hy) hu, (conjugacy hx.1.2.1).symm⟩

private theorem inlet_chart (hc : 0 < c) (s : ℝ) :
    inlet b s = chart r b c (s / c, 1) := by
  simp [chart, inlet, mul_div_cancel₀ _ hc.ne']

private theorem outlet_chart (s : ℝ) :
    outlet c (height r b c s) = chart r b c (1, s / c) := by
  simp [chart, outlet, height]

private theorem unit_ratio (hs : s ∈ Ioo 0 c) : s / c ∈ Ioo 0 1 :=
  ⟨div_pos hs.1 (hs.1.trans hs.2), (div_lt_one (hs.1.trans hs.2)).mpr hs.2⟩

private theorem top (hs : s ∈ Ioc 0 1) : (s, 1) ∈ off :=
  ⟨⟨⟨hs.1.le, hs.2⟩, zero_le_one, le_rfl⟩, by simp⟩

private theorem east (hs : s ∈ Ioc 0 1) : (1, s) ∈ off :=
  ⟨⟨⟨zero_le_one, le_rfl⟩, hs.1.le, hs.2⟩, by simp⟩

private theorem inside (hx : x ∈ off) (hp : 0 < level x) :
    chart r b c x ∈ (sector hr hb hc).inside := by
  refine ⟨⟨x, hx, rfl⟩, ?_⟩
  change 0 < level (coord r b c (chart r b c x))
  rwa [coord_chart hr hb hc hx.1.2.1]

theorem gates : (sector hr hb hc).Gates (inlet b) (outlet c) := by
  have hd : deriv (outlet c) 0 = (0, 1) :=
    ((hasDerivAt_const (0 : ℝ) c).prodMk (hasDerivAt_id' (0 : ℝ))).deriv
  refine ⟨⟨1, ⟨zero_lt_one, le_rfl⟩, by simp [inlet, sector, chart]⟩,
    ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp [outlet, sector, chart, Real.zero_rpow hr.ne']⟩,
    analyticAt_id.prod analyticAt_const, analyticAt_const.prod analyticAt_id, ?_, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hc] with s hs
    rw [inlet_chart (r := r) hc s]
    exact inside hr hb hc (top (Ioo_subset_Ioc_self (unit_ratio hs)))
      (by simpa [level] using (unit_ratio hs).1)
  · filter_upwards [Ioo_mem_nhdsGT hb] with y hy
    have hy' := unit_ratio hy
    have ha : (y / b) ^ r⁻¹ ∈ Ioc 0 1 :=
      ⟨Real.rpow_pos_of_pos hy'.1 _, (Real.rpow_lt_one hy'.1.le hy'.2 (inv_pos.mpr hr)).le⟩
    have he : outlet c y = chart r b c (1, (y / b) ^ r⁻¹) := by
      simp [chart, outlet, Real.rpow_inv_rpow hy'.1.le hr.ne', mul_div_cancel₀ _ hb.ne']
    rw [he]
    exact inside hr hb hc (east ha) (by simpa [level] using ha.1)
  rw [hd]
  simpa [det, field, outlet] using hc.ne'

private theorem passage (hs : s ∈ Ioo 0 c) :
    ∃ t γ, Arc (field r) (inlet b s) (outlet c (height r b c s)) t γ ∧
      MapsTo γ (Icc 0 t) (sector hr hb hc).region ∧
      ∀ u ∈ Ioo 0 t, γ u ∉ range (outlet c) := by
  let C := sector hr hb hc
  have ratio := unit_ratio hs
  have hh := Ioo_subset_Ioc_self ratio
  have a : Runs (field r) C.region (inlet b s) (outlet c (height r b c s)) := by
    rw [inlet_chart (r := r) hc, outlet_chart]
    exact (C.leaves _ (top hh) _ (east hh)).mpr (.inr ⟨ratio.1, ratio.2, by simp [level]⟩)
  obtain ⟨t, γ, hγ, hm⟩ := C.has_arc a
  refine ⟨t, γ, hγ, hm, ?_⟩
  rintro u hu ⟨z, hz⟩
  have hl := C.before hγ hm (Ioo_subset_Icc_self hu) (right_mem_Icc.mpr hγ.pos.le) hu.2
  rw [← hz, hγ.finish] at hl
  simp [Before, C, sector, coord, outlet, hc.ne'] at hl

theorem realizes : (sector hr hb hc).Realizes (inlet b) (outlet c) (height r b c) c b := by
  let C := sector hr hb hc
  have hhit (s) (hs : s ∈ Ioo 0 c) : height r b c s ∈ Ioo 0 b ∧
      (inlet b s, outlet c (height r b c s)) ∈ firstHit (field r) C.region (outlet c '' Ioo 0 b) := by
    have h := unit_ratio hs
    have hv : height r b c s ∈ Ioo 0 b :=
      ⟨mul_pos hb (Real.rpow_pos_of_pos h.1 _),
        mul_lt_of_lt_one_right hb (Real.rpow_lt_one h.1.le h.2 hr)⟩
    obtain ⟨t, γ, hγ, hm, hn⟩ := passage hr hb hc hs
    exact ⟨hv, ⟨_, hv, rfl⟩, t, γ, hγ.pos, hγ.start, hγ.finish, fun u hu => ⟨(hγ.run _ hu).1, hm hu⟩,
      fun u hu h => hn u hu (image_subset_range _ _ h)⟩
  refine ⟨hc, hb, fun δ hδ => ?_⟩
  ext ⟨s, v⟩
  constructor
  · rintro ⟨⟨hs, _⟩, h⟩
    exact ⟨hs, congrArg Prod.snd
      (firstHit_unique C.analytic (hhit _ (Ioo_subset_Ioo_right hδ.2 hs)).2 h)⟩
  rintro ⟨hs, e⟩
  change height r b c s = v at e
  subst v
  obtain ⟨hv, h⟩ := hhit _ (Ioo_subset_Ioo_right hδ.2 hs)
  exact ⟨⟨hs, hv⟩, h⟩

theorem identity_transition (hb : 0 < b) :
    SaddleOrNode (fun p : Plane => (p.1, -p.2)) 0 ∧
    ∃ C : Sector (fun p : Plane => (p.1, -p.2)) 0, C.Gates (inlet b) (outlet b) ∧
      C.Realizes (inlet b) (outlet b) id b b := by
  have hx : field 1 = fun p : Plane => (p.1, -p.2) := by ext p <;> simp [field]
  have hf : height 1 b b = id := by ext p; simp [height, mul_div_cancel₀ _ hb.ne']
  rw [← hx, ← hf]
  exact ⟨saddle zero_lt_one, _, gates zero_lt_one hb hb, realizes zero_lt_one hb hb⟩

include hr hb hc in
theorem germ : height r b c ∈ Named.elementaryGerms := by
  let C := sector hr hb hc
  have hg := gates hr hb hc
  have hh : Continuous (height r b c) :=
    continuous_const.mul ((Real.continuous_rpow_const hr.le).comp (continuous_id.div_const _))
  have hz : height r b c 0 = 0 := by simp [height, Real.zero_rpow hr.ne']
  refine ⟨field r, 0, inlet b, outlet c, saddle hr, hg.inAnalytic, hg.outAnalytic, ?_, hg.approaching,
    C.chart, C.cont, C.inj, C.center, univ, univ_mem, fun _ _ _ _ h => congrArg Prod.snd h, ?_⟩
  · simpa only [hz] using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [Ioo_mem_nhdsGT hc] with s hs
  obtain ⟨t, γ, hγ, hm, hn⟩ := passage hr hb hc hs
  exact ⟨t, γ, hγ, fun u hu h => hn u hu (image_subset_range _ _ h), C.orderedArc hγ hm⟩

private theorem height_analytic (hc : 0 < c) (hs : 0 < s) :
    AnalyticAt ℝ (height r b c) s := by
  have h : AnalyticAt ℝ (fun s => b * Real.exp (Real.log (s / c) * r)) s :=
    analyticAt_const.mul ((((analyticAt_id.div_const).log (div_pos hs hc)).mul analyticAt_const).rexp')
  apply h.congr
  filter_upwards [eventually_gt_nhds hs] with u hu
  simp [height, Real.rpow_def_of_pos (div_pos hu hc)]

/-- Already in the graph-only language each full power transition
on its natural positive interval is a named predicate. -/
theorem named (d : Named.elementaryGerms → ℝ) (e : Bool) (P : Named.Predicates) :
    ∃ R : (Named.language Named.elementaryGerms d e P).Relations 2, ∀ w : Fin 2 → ℝ,
      FirstOrder.Language.Structure.RelMap R w ↔
        (w 0, w 1) ∈ sectionGraph (field r) (sector hr hb hc).region
          (Ioo 0 c) (Ioo 0 b) (inlet b) (outlet c) := by
  let g : Named.elementaryGerms := ⟨height r b c, germ hr hb hc⟩
  let S : Named.Representative Named.elementaryGerms d :=
    ⟨g, c, hc, .inr (fun _ h => height_analytic hc h.1), Ioo 0 c, Subset.rfl, Ioo_subset_Icc_self⟩
  refine ⟨Named.Relations.transition S, fun w => ?_⟩
  rw [(realizes hr hb hc).2.2 c ⟨hc, le_rfl⟩]
  change (w 0 ∈ Ioo 0 c ∧ S.value (w 0) = w 1) ↔
    w 0 ∈ Ioo 0 c ∧ height r b c (w 0) = w 1
  exact and_congr_right fun h => by simp [Named.Representative.value, S, g, h.1.ne']

end DulacOmin.LinearSaddle
