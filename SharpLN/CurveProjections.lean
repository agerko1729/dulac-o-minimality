module

public import SharpLN.BufferedSample
public import SharpLN.CurvePiece

@[expose] public section

/-!
# Reduction to planar area estimates

All projections are taken on a compact part of the complex
curve, including its boundary. A vertical-interval obstruction
replaces the ball-area and loop-length arguments. The size of
the required images is independent of the width of the annulus.
-/

namespace SharpLN.Annular

open AnnularRecursion Set Function Filter MeasureTheory Ray LateralEscape
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Product ι} {l : ℝ} {m B d : ℕ}
  (G : Chain A l m B) (T : Tests ι m d) (i : ι) {u v q w : ℝ}

/-- The three planar projections needed for lateral separation.
Only the one involving log depth requires an energy estimate. -/
structure Chain.ProjectionBounds (ν : Measure ℝ) (q : ℝ) : Prop where
  total : ν.real univ ≤ areaBudget A B q
  depth : ∀ (k : A.Coord) (a : ℝ), ν.real (Icc a (a + 1/4)) ≤ 8 * threshold B q →
    volume.real (proj (G.coord T i k) (G.logDepth T i) (G.logDepth T i) a (a+1/4)) ≤ margin B / 12
  lateral : ∀ (k : A.Coord) (a b : ℝ), ν.real (Icc a b) ≤ 8 * threshold B q →
    volume.real (proj (G.coord T i k) (G.logDepth T i) (G.maxMod T i) a b) ≤ margin B ^ 2 / 8
  imag : ∀ (k : A.Coord) (a b : ℝ), ν.real (Icc a b) ≤ 8 * threshold B q →
    volume.real (proj (G.coord T i k) (G.logDepth T i) (Complex.im ∘ G.coord T i k) a b) ≤ margin B / 8

theorem Chain.clear_of_projections (hi : i ∈ A.euler) (hp : ∀ j ∈ A.euler, 0 < A.inner j)
    (hr : G.CurveRank T i) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : G.ProjectionBounds T i ν q) (huv : u ≤ v)
    (hs : ν.real (Icc (u-1/4) (v+1/4)) ≤ 8 * threshold B q) :
    G.ClearWalls T i (cutRadius B v) (cutRadius B u) := by
  have : CompactSpace (G.piece T i) := isCompact_iff_compactSpace.mp (G.piece_compact T i hp)
  have he : u - 1/4 + 1/4 = u := sub_add_cancel _ _
  have hlo := (measureReal_mono (μ := ν) (Icc_subset_Icc le_rfl
    (by linarith : u-1/4+1/4 ≤ v+1/4))).trans hs
  have hhi := (measureReal_mono (μ := ν) (Icc_subset_Icc (by linarith : u-1/4 ≤ v) le_rfl)).trans hs
  have hk (k : A.Coord) : ∃ r ∈ Ioo (outer B) (phaseRadius B), ∀ x : G.piece T i,
      G.logDepth T i x ∈ Icc u v → G.maxMod T i x ≤ phaseRadius B → ‖G.coord T i k x‖ ≠ r := by
    have hl := h.depth k (u-1/4) hlo
    rw [he] at hl
    exact missing_radius (G.coord_cont T i k) (G.maxMod_cont T i) (G.logDepth_cont T i hi)
      (margin_pos G.format_ge) (G.piece_opens T i hr k) hl (h.depth k v hhi)
      (h.lateral k _ _ hs) (h.imag k _ _ hs)
  choose R hR hm using hk
  refine ⟨R, hR, fun y hy hbox k => ?_⟩
  let x : G.piece T i := ⟨y,
    A.P_subset_K _ (A.K_subset_P (phase_lt_height G.format_ge) hy.1), hy.2.2⟩
  have hmax : G.maxMod T i x ≤ phaseRadius B :=
    (pi_norm_le_iff_of_nonneg (zero_le_one.trans (radius_ge G.format_ge))).mpr (A.coords_bound hy.1)
  have hdepth : G.logDepth T i x ∈ Icc u v := by
    have hpos := norm_pos_iff.mpr (hy.1.2 i hi).1
    have hh := hy.2.1
    change cutRadius B v ≤ ‖y i‖ ∧ ‖y i‖ ≤ cutRadius B u at hh
    rw [← Real.exp_log hpos, cutRadius, cutRadius, Real.exp_le_exp, Real.exp_le_exp] at hh
    change u ≤ Real.log (outer B) - Real.log ‖y i‖ ∧ Real.log (outer B) - Real.log ‖y i‖ ≤ v
    constructor <;> linarith [hh.1, hh.2]
  exact (hbox k).lt_of_ne (hm k x hdepth hmax)

/-- A finite sample on a regular omitted-row curve with the
projection bounds supplies all data of the annular induction. -/
theorem Chain.sample_of_projections (hi : i ∈ A.euler) (hp : ∀ j ∈ A.euler, 0 < A.inner j)
    (hw : 0 ≤ w) (hq : 1 ≤ q)
    (hchild : AtMost RegularCounts (2 * Fintype.card ι - 1) (A.euler.card - 1)
      (growth B) (2 * d) w)
    {k : ℕ} (z : Fin k → V ι) (hinj : Injective z) (hz : ∀ j, G.RegularOn T (Strip.R B) (z j))
    (hr : G.CurveRank T i) {ν : Measure ℝ} [IsFiniteMeasure ν] (h : G.ProjectionBounds T i ν q) :
    CurveSample G i d k q w :=
  G.buffered_sample T i hi hp hw hq hchild z hinj hz ν h.total
    fun _ _ _ huv _ hs => G.clear_of_projections T i hi hp hr h (by linarith) hs

end

end SharpLN.Annular
