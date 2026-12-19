module

public import SharpLN.CompactCosts
public import SharpLN.CompactTables
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Compactifying each coordinate (§9.2)

Use the increasing map to the open unit interval in the paper.
Input tables test membership at the compactified tuple, so their
complements have the correct ambient range automatically.
-/

namespace SharpLN.Presentation

open LN Filtration Set TopologicalSpace

set_option autoImplicit false

noncomputable section

variable {n F D : ℕ} {R : Blocks} {X : Set (RealSpace n)}

def compress (x : ℝ) := 1 / 2 + x / (2 * (1 + |x|))

theorem continuous_compress : Continuous compress :=
  continuous_const.add (continuous_id.div
    (continuous_const.mul (continuous_const.add continuous_abs)) (fun x => by positivity))

theorem compress_strictMono : StrictMono compress := by
  intro x y h
  unfold compress
  apply add_lt_add_right
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans h.le)]
    linarith
  · rcases le_total 0 y with hy | hy
    · rw [abs_of_nonpos hx, abs_of_nonneg hy]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hy]
    · rw [abs_of_nonpos hx, abs_of_nonpos hy]
      linarith

theorem compress_mem (x : ℝ) : compress x ∈ Ioo 0 1 := by
  have hd : 0 < 2 * (1 + |x|) := by positivity
  have hlo : -(1/2 : ℝ) < x / (2 * (1 + |x|)) :=
    (lt_div_iff₀ hd).mpr (by linarith [neg_abs_le x])
  have hhi : x / (2 * (1 + |x|)) < (1/2 : ℝ) :=
    (div_lt_iff₀ hd).mpr (by linarith [le_abs_self x])
  unfold compress
  constructor <;> linarith

theorem compress_range : range compress = Ioo 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact compress_mem x
  · intro t ht
    have hlo : 0 < t := ht.1
    have hhi : 0 < 1-t := sub_pos.mpr ht.2
    by_cases h : 2*t ≤ 1
    · refine ⟨(2*t - 1) / (2*t), ?_⟩
      have hs : (2*t - 1) / (2*t) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      rw [compress, abs_of_nonpos hs]
      field_simp
      ring
    · refine ⟨(2*t - 1) / (2*(1-t)), ?_⟩
      have hs : 0 ≤ (2*t - 1) / (2*(1-t)) := div_nonneg (by linarith) (by positivity)
      rw [compress, abs_of_nonneg hs]
      field_simp
      ring

theorem embedding_compress : Topology.IsEmbedding compress :=
  compress_strictMono.isEmbedding_of_ordConnected (by rw [compress_range]; infer_instance)

theorem mapped_embedding (n : ℕ) : Topology.IsEmbedding (mapped (n := n) compress) :=
  Topology.IsEmbedding.piMap (fun _ => embedding_compress)

theorem mapped_box (x : RealSpace n) : mapped compress x ∈ Icc 0 1 :=
  ⟨fun i => (compress_mem (x i)).1.le, fun i => (compress_mem (x i)).2.le⟩

def compressed (X : Set (RealSpace n)) : Compact n :=
  ⟨closure (mapped compress '' X), isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal (image_subset_iff.mpr (fun x _ => mapped_box x)) isClosed_Icc)⟩

theorem recover (X : Set (RealSpace n)) :
    mapped compress ⁻¹' (compressed X : Set (RealSpace n)) = closure X :=
  ((mapped_embedding n).isInducing.closure_eq_preimage_closure_image X).symm

/-- Pull back a compact limit along the change of coordinates. -/
theorem table_recover {A : Assignment} (h : IsClosed X) (hn : n ≤ F)
    (hp : compressed X ∈ family A n F D) : table compress A n X F (D+1) := by
  have ht := table_leaf (g := compress) hn hp
  rwa [recover, h.closure_eq] at ht

end

end SharpLN.Presentation
