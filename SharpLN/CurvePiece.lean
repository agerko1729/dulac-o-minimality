module

public import SharpLN.CurveOpen
public import SharpLN.RayPair
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# A compact piece of the omitted-row curve

The ambient coordinates and the scaled reciprocals are continuous
on the compact piece. The rank condition gives a holomorphic
parameter at every point. Below the outermost wall, almost every
modulus of each augmented coordinate is a level of local openness.
-/

namespace SharpLN.Annular

open Set Function Filter MeasureTheory Ray AnnularRecursion
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Product ι} {l : ℝ} {m B d : ℕ}
  (G : Chain A l m B) (T : Tests ι m d) (i : ι)

def heightRadius (B : ℕ) := 1 + 5 * margin B

theorem phase_lt_height (hB : 2 ≤ B) : phaseRadius B < heightRadius B := by
  unfold phaseRadius heightRadius
  linarith [margin_pos hB]

include G in
theorem Chain.height_lt : heightRadius B < l := by
  unfold heightRadius
  linarith [extension_room G.format_ge G.enlarged G.gap_le, margin_pos G.format_ge]

def Chain.piece := A.K (heightRadius B) ∩ Curve.locus (G.system T) i

def Chain.CurveRank : Prop :=
  ∀ x ∈ G.piece T i, ∃ k, ∀ v, v k = 0 → (∀ j ≠ i, fderiv ℂ (G.system T) x v j = 0) → v = 0

def Chain.coord (k : A.Coord) (x : G.piece T i) := A.coords x.val k

def Chain.maxMod (x : G.piece T i) := ‖A.coords x.val‖

def Chain.logDepth (x : G.piece T i) := Real.log (outer B) - Real.log ‖x.val i‖

theorem Chain.piece_in (x : G.piece T i) : x.val ∈ A.P l :=
  A.K_subset_P G.height_lt x.property.1

theorem Chain.piece_compact (hp : ∀ j ∈ A.euler, 0 < A.inner j) : IsCompact (G.piece T i) := by
  let K := A.K (heightRadius B)
  have hc : IsCompact K := A.compact_K _ hp
  let f (x : V ι) (j : Rest i) := G.system T x j.val
  have hf : ContinuousOn f K := continuousOn_pi.mpr fun j x hx =>
    ((continuous_apply j.val).continuousAt.comp
      (G.system_diff T (A.K_subset_P G.height_lt hx)).continuousAt).continuousWithinAt
  have he : G.piece T i = {x ∈ K | f x = 0} := by
    ext x
    exact and_congr_right fun _ => ⟨fun h => funext fun j => h _ j.property,
      fun h j hj => congrFun h ⟨j, hj⟩⟩
  rw [he]
  exact hc.of_isClosed_subset (hc.isClosed.isClosed_eq hf continuousOn_const) (fun _ h => h.1)

omit [DecidableEq ι] in
theorem Product.coords_smooth (k : A.Coord) {x : V ι} {s : ℝ} (hx : x ∈ A.P s) :
    ContDiffAt ℂ 1 (fun y => A.coords y k) x := by
  cases k with
  | inl j => exact contDiffAt_pi.mp contDiffAt_id j
  | inr j => exact contDiffAt_const.div (contDiffAt_pi.mp contDiffAt_id j.val) (Product.nonzero hx j.property)

theorem Chain.coord_cont (k : A.Coord) : Continuous (G.coord T i k) :=
  continuous_iff_continuousAt.mpr fun x =>
    (Product.coords_smooth k (G.piece_in T i x)).continuousAt.comp continuous_subtype_val.continuousAt

theorem Chain.maxMod_cont : Continuous (G.maxMod T i) := (continuous_pi (G.coord_cont T i)).norm

theorem Chain.logDepth_cont (hi : i ∈ A.euler) : Continuous (G.logDepth T i) := by
  apply continuous_const.sub
  apply (G.coord_cont T i (.inl i)).norm.log
  exact fun x => norm_ne_zero_iff.mpr (Product.nonzero (G.piece_in T i x) hi)

theorem Chain.piece_nhds (x : G.piece T i) (hx : G.maxMod T i x < heightRadius B) :
    ∀ᶠ y in 𝓝 x.val, y ∈ Curve.locus (G.system T) i → y ∈ G.piece T i := by
  have ht (k : A.Coord) : ‖A.coords x.val k‖ < heightRadius B :=
    (norm_le_pi_norm _ k).trans_lt hx
  have h : x.val ∈ A.P (heightRadius B) := (A.mem_P_iff _ _).mpr
    ⟨fun j => ht (.inl j), fun j hj => ⟨(x.property.1.2 j hj).1, ht (.inr ⟨j, hj⟩)⟩⟩
  filter_upwards [(A.isOpen_P _).mem_nhds h] with y hy hm
  exact ⟨A.P_subset_K _ hy, hm⟩

theorem Chain.piece_opens (h : G.CurveRank T i) (k : A.Coord) :
    ∀ᵐ r : ℝ, LateralEscape.Opens (G.coord T i k) (G.maxMod T i) (heightRadius B) r := by
  apply Curve.opens_ae
  intro x hx
  obtain ⟨j, hj⟩ := h _ x.property
  have hp : Curve.Pivot (G.system T) i (fun y => y j) x.val := by
    unfold Curve.Pivot
    rw [(hasFDerivAt_apply (𝕜 := ℂ) j x.val).fderiv]
    exact hj
  exact Curve.constant_or_open inter_subset_right x (G.piece_nhds T i x hx)
    (G.system_contDiffAt T 1 (G.piece_in T i x)) (contDiffAt_pi.mp contDiffAt_id j) hp
    (Product.coords_smooth k (G.piece_in T i x))

end

end SharpLN.Annular
