module

public import SharpLN.SheetProjections
public import SharpLN.ProjectionScale
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Area bounds for the three lateral projections

Fix the mass measure using a partition with equal weights.
For the projection involving log depth, change the weight of the
distinguished coordinate on the quarter-unit interval. The second
partition gives either a graph over an original sheet or a graph
over the distinguished coordinate. For the latter, the small
disc of that coordinate cancels the loss from log differentiation.
-/

namespace SharpLN.Annular

open Set Function MeasureTheory PlanarCost AnnularRecursion LateralEscape

noncomputable section

set_option autoImplicit false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Product ι} {l : ℝ} {m B d : ℕ}
  (G : Chain A l m B) (T : Tests ι m d) (i : ι) {q : ℝ}

private theorem norm_dist {E : Type*} [NormedAddCommGroup E] (x y : E) :
    dist ‖x‖ ‖y‖ ≤ dist x y := by
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_norm_sub_norm_le _ _

private theorem im_dist (x y : ℂ) : dist x.im y.im ≤ dist x y := by
  rw [Real.dist_eq, dist_eq_norm]
  exact Complex.abs_im_le_norm (x-y)

theorem Chain.depth_radius (hi : i ∈ A.euler) {a b : ℝ} {x : G.piece T i}
    (hx : G.logDepth T i x ∈ Icc a b) :
    ‖G.coord T i (.inl i) x‖ ∈ Icc (cutRadius B b) (cutRadius B a) := by
  have hp := norm_pos_iff.mpr ((x.property.1.2 i hi).1)
  change cutRadius B b ≤ ‖x.val i‖ ∧ ‖x.val i‖ ≤ cutRadius B a
  rw [← Real.exp_log hp, cutRadius, cutRadius, Real.exp_le_exp, Real.exp_le_exp]
  unfold Chain.logDepth at hx
  constructor <;> linarith [hx.1, hx.2]

theorem Chain.depth_dist {r : ℝ} (hr : 0 < r) (x y : G.piece T i)
    (hx : r ≤ ‖G.coord T i (.inl i) x‖) (hy : r ≤ ‖G.coord T i (.inl i) y‖) :
    r * dist (G.logDepth T i x) (G.logDepth T i y) ≤
      dist (G.coord T i (.inl i) x) (G.coord T i (.inl i) y) := by
  unfold Chain.logDepth
  rw [dist_sub_left]
  exact (log_dist hr hx hy).trans (norm_dist _ _)

variable (p : Curve.Sheets (G.coord T i) (G.pivotSet T i) (fun _ => 1) (51/50))

private theorem base_slope (j : Fin p.n) {x y : G.piece T i} (hx : x ∈ p.dom j) (hy : y ∈ p.dom j)
    (k : A.Coord) : dist (G.coord T i k x) (G.coord T i k y) ≤
      51/50 * dist (p.proj j x) (p.proj j y) := by
  simpa only [one_mul, mul_one, Curve.Sheets.proj] using p.dist_le j x hx y hy k

private theorem lateral_bound [CompactSpace (G.piece T i)] (hi : i ∈ A.euler) (hq : 1 ≤ q)
    (k : A.Coord) (a b : ℝ)
    (hs : p.measure.real (G.logDepth T i ⁻¹' Icc a b) ≤ 8 * threshold B q) :
    volume.real (proj (G.coord T i k) (G.logDepth T i) (G.maxMod T i) a b) ≤ margin B ^ 2 / 8 ∧
    volume.real (proj (G.coord T i k) (G.logDepth T i) (Complex.im ∘ G.coord T i k) a b) ≤ margin B / 8 := by
  let S := G.logDepth T i ⁻¹' Icc a b
  have hS : MeasurableSet S := (G.logDepth_cont T i hi).measurable measurableSet_Icc
  have h (f : G.piece T i → ℝ)
      (hf : ∀ j, ∀ x ∈ p.dom j, ∀ y ∈ p.dom j,
        dist (f x) (f y) ≤ 51/50 * dist (p.proj j x) (p.proj j y)) :
      volume.real (proj (G.coord T i k) (G.logDepth T i) f a b) ≤ margin B^2 / 8 := by
    have ht : volume.real (proj (G.coord T i k) (G.logDepth T i) f a b) ≤
        2 * (51/50)^2 * p.measure.real S := by
      apply p.graph_le (G.coord_cont T i) hS (by norm_num)
      intro j x hx y hy
      rw [Prod.dist_eq]
      exact max_le ((norm_dist _ _).trans (base_slope G T i p j hx.1 hy.1 k)) (hf j x hx.1 y hy.1)
    obtain ⟨_, hb, _, hd⟩ := scale_bounds G.format_ge hq
    have hh := mul_le_mul_of_nonneg_right hb (margin_pos G.format_ge).le
    change p.measure.real S ≤ _ at hs
    nlinarith only [hh, ht, hs, hd, sq_nonneg (margin B)]
  constructor
  · apply h
    intro j x hx y hy
    apply (norm_dist (A.coords x.val) (A.coords y.val)).trans
    exact (dist_pi_le_iff (by positivity)).mpr fun t => base_slope G T i p j hx hy t
  · refine (h _ fun j x hx y hy => (im_dist _ _).trans (base_slope G T i p j hx hy k)).trans ?_
    have hb := (scale_bounds G.format_ge hq).2.2.1
    nlinarith [margin_pos G.format_ge]

private theorem depth_bound [CompactSpace (G.piece T i)] (hi : i ∈ A.euler)
    (hp : ∀ j ∈ A.euler, 0 < A.inner j) (hreg : G.CurveRank T i)
    (hq : 1 ≤ q) (hf : SliceBound G d q) (k : A.Coord) (a : ℝ)
    (hsmall : p.measure.real (G.logDepth T i ⁻¹' Icc a (a+1/4)) ≤ 8 * threshold B q) :
    volume.real (proj (G.coord T i k) (G.logDepth T i) (G.logDepth T i) a (a+1/4)) ≤ margin B / 12 := by
  let J : A.Coord := .inl i
  let S := G.logDepth T i ⁻¹' Icc a (a+1/4)
  let t := depthScale B q
  let r := cutRadius B (a+1/4)
  let R := cutRadius B a
  have hS : MeasurableSet S := (G.logDepth_cont T i hi).measurable measurableSet_Icc
  have ht : 0 < t := (scale_bounds G.format_ge hq).1
  have hr : 0 < r := Real.exp_pos _
  have hR : 0 < R := Real.exp_pos _
  let τ (j : A.Coord) := if j = J then max 1 (t/r) else 1
  have hτ (j : A.Coord) : 1 ≤ τ j := by unfold τ; split <;> simp
  have hτ' : t/r ≤ τ J := by simp [τ]
  obtain ⟨e⟩ := G.weighted_sheets T i hp hreg τ (fun j => zero_lt_one.trans_le (hτ j))
    (by norm_num : 1 < (51/50 : ℝ))
  let g := fun x => (‖G.coord T i k x‖, G.logDepth T i x)
  let f := stretch t ∘ g
  have hrad (x : G.piece T i) (hx : x ∈ S) : ‖G.coord T i J x‖ ∈ Icc r R := G.depth_radius T i hi hx
  have he (j : Fin e.n) (x : G.piece T i) (hx : x ∈ e.dom j ∩ S)
      (y : G.piece T i) (hy : y ∈ e.dom j ∩ S) :
      dist (f x) (f y) ≤ 51/50 * τ (e.key j) * dist (e.proj j x) (e.proj j y) := by
    have hh := e.dist_le j x hx.1 y hy.1
    change dist (‖G.coord T i k x‖, t * G.logDepth T i x) (‖G.coord T i k y‖, t * G.logDepth T i y) ≤ _
    rw [Prod.dist_eq]
    apply max_le
    · exact (norm_dist _ _).trans ((le_mul_of_one_le_left dist_nonneg (hτ k)).trans (hh k))
    have hd := G.depth_dist T i hr x y (hrad x hx.2).1 (hrad y hy.2).1
    calc
      dist (t * G.logDepth T i x) (t * G.logDepth T i y) =
          t * dist (G.logDepth T i x) (G.logDepth T i y) := by
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos ht, Real.dist_eq]
      _ = (t/r) * (r * dist (G.logDepth T i x) (G.logDepth T i y)) := by rw [← mul_assoc, div_mul_cancel₀ _ hr.ne']
      _ ≤ (t/r) * dist (G.coord T i J x) (G.coord T i J y) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_right hτ' dist_nonneg).trans (hh J)
  apply depth_projection_bound G.format_ge hq a hsmall
  change t * volume.real (g '' S) ≤ _
  rw [← stretched t ht.le, ← image_comp]
  apply p.mixed (G.coord_cont T i) e J hS (by norm_num) (by positivity) hR.le
    (fun x hx => (hrad x hx).2) (G.pivot_samples T i hf hp J)
  intro j
  by_cases hj : τ (e.key j) = 1
  · left
    intro j' x hx y hy
    have h₁ := he j x hx.2 y hy.2
    rw [hj, mul_one] at h₁
    have h₂ := base_slope G T i p j' hx.1 hy.1 (e.key j)
    change dist (e.proj j x) (e.proj j y) ≤ _ at h₂
    change dist (f x) (f y) ≤ _
    linarith only [h₁, h₂, dist_nonneg (x := p.proj j' x) (y := p.proj j' y)]
  right
  have hj' : e.key j = J := by by_contra h; exact hj (by simp [τ, h])
  refine ⟨hj', fun x hx y hy => ?_⟩
  have hv : τ (e.key j) = t/r := by
    have hb : 1 ≤ t/r := le_of_not_ge fun h => hj (by simp [τ, hj', max_eq_left h])
    simp [τ, hj', max_eq_right hb]
  refine (he j x hx y hy).trans ?_
  rw [hv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) dist_nonneg

/-- Existence of the measure needed for all projection bounds. -/
theorem Chain.projection_measure (hi : i ∈ A.euler) (hp : ∀ j ∈ A.euler, 0 < A.inner j)
    (hreg : G.CurveRank T i) (hq : 1 ≤ q) (hf : SliceBound G d q) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ G.ProjectionBounds T i ν q := by
  have : CompactSpace (G.piece T i) := isCompact_iff_compactSpace.mp (G.piece_compact T i hp)
  obtain ⟨p⟩ := G.weighted_sheets T i hp hreg (fun _ => 1) (fun _ => zero_lt_one)
    (by norm_num : 1 < (51/50 : ℝ))
  have hc := G.coord_cont T i
  have : IsFiniteMeasure p.measure := p.finite_measure hc
  let ν := p.measure.map (G.logDepth T i)
  have hD := (G.logDepth_cont T i hi).measurable
  have he (a b : ℝ) : ν.real (Icc a b) = p.measure.real (G.logDepth T i ⁻¹' Icc a b) :=
    map_measureReal_apply hD measurableSet_Icc
  refine ⟨ν, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [show ν.real univ = p.measure.real univ from map_measureReal_apply hD MeasurableSet.univ,
      p.measure_cost hc MeasurableSet.univ]
    exact G.sheet_budget T i hp hf p
  · exact fun k a h => depth_bound G T i p hi hp hreg hq hf k a (by rwa [← he])
  · exact fun k a b h => (lateral_bound G T i p hi hq k a b (by rwa [← he])).1
  · exact fun k a b h => (lateral_bound G T i p hi hq k a b (by rwa [← he])).2

theorem Chain.sample_of_rank (hi : i ∈ A.euler) (hp : ∀ j ∈ A.euler, 0 < A.inner j)
    {w : ℝ} (hw : 0 ≤ w) (hq : 1 ≤ q)
    (hchild : AtMost RegularCounts (2 * Fintype.card ι - 1) (A.euler.card - 1)
      (growth B) (2 * d) w)
    {k : ℕ} (z : Fin k → Ray.V ι) (hinj : Injective z) (hz : ∀ j, G.RegularOn T (Strip.R B) (z j))
    (hr : G.CurveRank T i) (hf : SliceBound G d q) :
    CurveSample G i d k q w := by
  obtain ⟨ν, hν, h⟩ := G.projection_measure T i hi hp hr hq hf
  exact G.sample_of_projections T i hi hp hw hq hchild z hinj hz hr h

end

end SharpLN.Annular
