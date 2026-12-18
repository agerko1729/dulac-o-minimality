module

public import SharpLN.RayBand
public import SharpLN.RayBox

@[expose] public section

/-!
# The sample count between two cuts

The geometric hypothesis is proximity in the augmented coordinates
to at most twice the transverse bound in samples. The lateral
walls, compactness, genericity and exit estimate then give the
two-cut inequality required in `CurveSample`.
-/

namespace SharpLN.Annular

open AnnularRecursion Strips Set Function Filter MeasureTheory Ray
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Product ι} {l : ℝ} {m B d : ℕ}
  (G : Chain A l m B) (T : Tests ι m d) (i : ι) {a b q w : ℝ}

/-- Curve in the counting product, including the two cuts. -/
def Chain.band (a b : ℝ) : Set (V ι) :=
  {y | y ∈ A.K (phaseRadius B) ∧ ‖y i‖ ∈ Icc a b ∧ ∀ j ≠ i, G.system T y j = 0}

/-- Ambient proximity in the augmented coordinates suffices. -/
def Chain.NearCuts (a b q : ℝ) : Prop :=
  ∃ n : ℕ, (n : ℝ) ≤ 2*q ∧ ∃ c : Fin n → A.Coord → ℂ,
    ∀ y ∈ G.band T i a b, ∃ j, ∀ k,
      ‖A.coords y k - c j k‖ ≤ (2 + 6 * Real.sqrt q) * margin B / (128 * (1+q)^2)

/-- All the weak lateral inequalities become strict on the band. -/
def Chain.ClearWalls (a b : ℝ) : Prop :=
  ∃ R : A.Coord → ℝ, (∀ k, R k ∈ Ioo (outer B) (phaseRadius B)) ∧
    ∀ y ∈ G.band T i a b, (∀ k, ‖A.coords y k‖ ≤ R k) → ∀ k, ‖A.coords y k‖ < R k

theorem Chain.NearCuts.clearWalls (hq : 0 ≤ q) (hnear : G.NearCuts T i a b q) :
    G.ClearWalls T i a b := by
  obtain ⟨n, hn, c, hc⟩ := hnear
  exact lateral_walls (G.band T i a b) A.coords
    (margin B) q (margin_pos G.format_ge) hq n hn c (fun y hy _ => hc y hy)

theorem Chain.walls_count (hi : i ∈ A.euler) (hp : ∀ j ∈ A.euler, 0 < A.inner j)
    (hw : 0 ≤ w)
    (hchild : AtMost RegularCounts (2 * Fintype.card ι - 1) (A.euler.card - 1)
      (growth B) (2 * d) w)
    (hwalls : G.ClearWalls T i a b)
    {α : Type*} [Finite α] (z : α → V ι) (hinj : Injective z)
    (hm : ∀ j, ‖z j i‖ ∈ Ioo a b) (hz : ∀ j, G.RegularOn T (Strip.R B) (z j)) :
    (Nat.card α : ℝ) ≤ 2 * ((100 / Strip.β B) ^ (2 * Fintype.card ι) * w) := by
  obtain ⟨R, hR, hclear⟩ := hwalls
  let W := A.walls R
  let ρ (y : V ι) := ‖y i‖
  let K := W ∩ ρ ⁻¹' Icc a b
  let L := K \ interior W
  have hρ : Continuous ρ := (continuous_apply i).norm
  have hK : IsCompact K := (A.compact_walls R).inter_right (isClosed_Icc.preimage hρ)
  have hL : IsCompact L := hK.inter_right isOpen_interior.isClosed_compl
  have hs : K ⊆ A.K (phaseRadius B) :=
    inter_subset_left.trans (A.walls_sub hp (fun k => (hR k).2.le))
  have ha (y : V ι) (hy : y ∈ L) : G.system T y ≠ line i (G.system T y i).re := by
    intro he
    have hband : y ∈ G.band T i a b := by
      refine ⟨hs hy.1, hy.1.2, fun j hj => ?_⟩
      rw [he, line, Pi.single_eq_of_ne hj]
    have hne (j : ι) (hj : j ∈ A.euler) := ((hs hy.1).2 j hj).1
    have hlt := hclear y hband (A.coords_walls hy.1.1 hne)
    exact hy.2 (mem_interior_iff_mem_nhds.mpr (A.walls_nhds hne hlt))
  have hnb {y : V ι} (hy : W ∈ 𝓝 y) (hv : ρ y ∈ Ioo a b) : K ∈ 𝓝 y :=
    inter_mem hy (hρ.continuousAt.preimage_mem_nhds (Icc_mem_nhds hv.1 hv.2))
  have he (y : V ι) (hy : y ∈ K) (hn : y ∉ L) (he₁ : ‖y i‖ ≠ a) (he₂ : ‖y i‖ ≠ b) :
      K ∈ 𝓝 y := by
    have hv : y ∈ interior W := by by_contra h; exact hn ⟨hy, h⟩
    exact hnb (mem_interior_iff_mem_nhds.mp hv)
      ⟨hy.2.1.lt_of_ne he₁.symm, hy.2.2.lt_of_ne he₂⟩
  have hsample (j : α) : K ∈ 𝓝 (z j) := by
    apply hnb _ (hm j)
    apply A.walls_nhds (fun k hk => ((hz j).1.2 k hk).1)
    intro k
    exact ((A.coords_bound (hz j).1 k).trans_lt (outer_gt G.format_ge)).trans (hR k).1
  exact G.band_count T hi hw hchild hK hs hL sdiff_subset ha he z hinj hsample
    (fun j => (hz j).2.1) (fun j => (hz j).2.2.1)

theorem Chain.near_cuts_count (hi : i ∈ A.euler) (hp : ∀ j ∈ A.euler, 0 < A.inner j)
    (hw : 0 ≤ w) (hq : 0 ≤ q)
    (hchild : AtMost RegularCounts (2 * Fintype.card ι - 1) (A.euler.card - 1)
      (growth B) (2 * d) w)
    (hnear : G.NearCuts T i a b q)
    {α : Type*} [Finite α] (z : α → V ι) (hinj : Injective z)
    (hm : ∀ j, ‖z j i‖ ∈ Ioo a b) (hz : ∀ j, G.RegularOn T (Strip.R B) (z j)) :
    (Nat.card α : ℝ) ≤ 2 * ((100 / Strip.β B) ^ (2 * Fintype.card ι) * w) := by
  exact G.walls_count T i hi hp hw hchild (hnear.clearWalls G T i hq) z hinj hm hz

def cutRadius (B : ℕ) (u : ℝ) := Real.exp (Real.log (outer B) - u)

theorem Chain.walls_pair {X : Type} [MeasurableSpace X] {k : ℕ}
    (hi : i ∈ A.euler) (hp : ∀ j ∈ A.euler, 0 < A.inner j)
    (hw : 0 ≤ w)
    (hchild : AtMost RegularCounts (2 * Fintype.card ι - 1) (A.euler.card - 1)
      (growth B) (2 * d) w)
    (x : Fin k → X) (z : Fin k → V ι) (hinj : Injective z)
    (hz : ∀ j, G.RegularOn T (Strip.R B) (z j))
    (σ : X → ℝ) (hm : Measurable σ) (hx : ∀ j, σ (x j) = ‖z j i‖)
    {u v : ℝ} (hwalls : G.ClearWalls T i (cutRadius B v) (cutRadius B u)) :
    (sampleMeasure x).real (depth (outer B) σ ⁻¹' Ioo u v) ≤
      2 * ((100 / Strip.β B) ^ (2 * Fintype.card ι) * w) := by
  let J := x ⁻¹' (depth (outer B) σ ⁻¹' Ioo u v)
  have hd : Measurable (depth (outer B) σ) := measurable_const.sub hm.log
  rw [sampleMeasure_real _ (hd measurableSet_Ioo)]
  change (Nat.card J : ℝ) ≤ _
  apply G.walls_count T i hi hp hw hchild hwalls (z ∘ Subtype.val)
    (hinj.comp Subtype.val_injective) _ (fun j : J => hz j.val)
  intro j
  have hr := norm_pos_iff.mpr ((hz j.val).1.2 i hi).1
  have h := j.property
  change Real.log (outer B) - Real.log (σ (x j.val)) ∈ Ioo u v at h
  rw [hx] at h
  change cutRadius B v < ‖z j.val i‖ ∧ ‖z j.val i‖ < cutRadius B u
  rw [← Real.exp_log hr, cutRadius, cutRadius, Real.exp_lt_exp, Real.exp_lt_exp]
  constructor <;> linarith [h.1, h.2]

theorem Chain.near_cuts_pair {X : Type} [MeasurableSpace X] {k : ℕ}
    (hi : i ∈ A.euler) (hp : ∀ j ∈ A.euler, 0 < A.inner j)
    (hw : 0 ≤ w) (hq : 0 ≤ q)
    (hchild : AtMost RegularCounts (2 * Fintype.card ι - 1) (A.euler.card - 1)
      (growth B) (2 * d) w)
    (x : Fin k → X) (z : Fin k → V ι) (hinj : Injective z)
    (hz : ∀ j, G.RegularOn T (Strip.R B) (z j))
    (σ : X → ℝ) (hm : Measurable σ) (hx : ∀ j, σ (x j) = ‖z j i‖)
    {u v : ℝ} (hnear : G.NearCuts T i (cutRadius B v) (cutRadius B u) q) :
    (sampleMeasure x).real (depth (outer B) σ ⁻¹' Ioo u v) ≤
      2 * ((100 / Strip.β B) ^ (2 * Fintype.card ι) * w) :=
  G.walls_pair T i hi hp hw hchild x z hinj hz σ hm hx (hnear.clearWalls G T i hq)

end

end SharpLN.Annular
