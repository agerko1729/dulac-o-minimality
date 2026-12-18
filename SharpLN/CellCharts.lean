module

public import SharpLN.CompactProducts
public import SharpLN.VerticalCells

@[expose] public section

/-!
# Coordinates of an individually cylindrical cell (§8.3)

A coordinate chart retains the band coordinates and continuously
reinserts the omitted graph coordinates. Over the open image the
closure has no extra points. Consequently that image is the
difference of the projections of the closure and the missing
frontier.
-/

namespace SharpLN.Presentation

open LN Filtration Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n k : ℕ} {B : Set (RealSpace n)}

/-- The inverse need be continuous only on the projected set. -/
structure CellChart (B : Set (RealSpace n)) (k : ℕ) where
  index : Fin k ↪ Fin n
  decode : RealSpace k → RealSpace n
  recover : ∀ x ∈ B, decode (project index x) = x
  continuous : ContinuousOn decode (project index '' B)
  open_image : IsOpen (project index '' B)

namespace CellChart

theorem dimension (c : CellChart B k) : k ≤ n := by
  simpa using Fintype.card_le_of_injective c.index c.index.injective

theorem back (c : CellChart B k) {x : RealSpace k} (hx : x ∈ project c.index '' B) :
    c.decode x ∈ B ∧ project c.index (c.decode x) = x := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [c.recover _ hy]
  exact ⟨hy, rfl⟩

theorem over_image (c : CellChart B k) {x : RealSpace n} (hx : x ∈ closure B)
    (hp : project c.index x ∈ project c.index '' B) : x ∈ B := by
  obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.mp hx
  have hs : Tendsto (fun i => project c.index (z i)) atTop (𝓝[project c.index '' B] (project c.index x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((continuous_project _).tendsto x).comp ht,
      Eventually.of_forall (fun i => mem_image_of_mem _ (hz i))⟩
  have hd := (c.continuous _ hp).tendsto.comp hs
  have he : c.decode (project c.index x) = x := tendsto_nhds_unique
    ((tendsto_congr' (Eventually.of_forall fun i => c.recover _ (hz i))).mp hd) ht
  exact he ▸ (c.back hp).1

theorem image_difference (c : CellChart B k) :
    project c.index '' B = project c.index '' closure B \ project c.index '' (closure B \ B) := by
  ext x
  constructor
  · intro hx
    refine ⟨image_mono subset_closure hx, ?_⟩
    rintro ⟨y, ⟨hy, hn⟩, rfl⟩
    exact hn (c.over_image hy hx)
  · rintro ⟨⟨y, hy, rfl⟩, hn⟩
    exact mem_image_of_mem _ (by_contra fun hy' => hn ⟨y, ⟨hy, hy'⟩, rfl⟩)

/-- The initial chart retains every coordinate of an open set. -/
def ofOpen (h : IsOpen B) : CellChart B n where
  index := Function.Embedding.refl _
  decode := id
  recover _ _ := rfl
  continuous := continuousOn_id
  open_image := by change IsOpen (id '' B); rwa [image_id]

theorem init_cont : Continuous (Fin.init : RealSpace (n+1) → RealSpace n) :=
  continuous_pi fun i => continuous_apply i.castSucc

theorem snoc_cont {U : Set (RealSpace k)} {f : RealSpace k → RealSpace n}
    {g : RealSpace k → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    ContinuousOn (fun y => (Fin.snoc (f y) (g y) : RealSpace (n+1))) U := by
  apply continuousOn_pi.mpr
  refine Fin.lastCases ?_ (fun j => ?_)
  · simpa only [Fin.snoc_last] using hg
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp_continuousOn hf

/-- A graph contributes no new independent coordinate. -/
def graphChart (c : CellChart B k) {f : RealSpace n → ℝ} (hf : ContinuousOn f B) :
    CellChart (sectionGraph B f) k := by
  let e := c.index.trans (left n 1)
  have he : project e '' sectionGraph B f = project c.index '' B := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Fin.init z, hz.1, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨Fin.snoc y (f y), by simp [sectionGraph, hy], ?_⟩
      change project c.index (Fin.init (Fin.snoc y (f y) : RealSpace (n+1))) = _
      rw [Fin.init_snoc]
  refine ⟨e, fun y => Fin.snoc (c.decode y) (f (c.decode y)), ?_, ?_, he.symm ▸ c.open_image⟩
  · intro z hz
    change Fin.snoc (c.decode (project c.index (Fin.init z))) (f (c.decode (project c.index (Fin.init z)))) = z
    rw [c.recover _ hz.1, ← hz.2, Fin.snoc_init_self]
  · rw [he]
    exact snoc_cont c.continuous (hf.comp c.continuous (fun _ hx => (c.back hx).1))

/-- Extend a coordinate projection by retaining the last coordinate. -/
def extendIndex (c : CellChart B k) : Fin (k+1) ↪ Fin (n+1) :=
  joinIndex c.index (Function.Embedding.refl _)

theorem extendIndex_snoc (c : CellChart B k) (x : RealSpace n) (t : ℝ) :
    project c.extendIndex (Fin.snoc x t) = Fin.snoc (project c.index x) t := by
  have he {a : ℕ} (y : RealSpace a) : Fin.snoc y t = join (y, fun _ : Fin 1 => t) := by
    refine funext (Fin.lastCases ?_ (fun j => ?_))
    · rw [Fin.snoc_last]
      exact (Fin.append_right y (fun _ : Fin 1 => t) 0).symm
    · rw [Fin.snoc_castSucc]
      exact (Fin.append_left y (fun _ : Fin 1 => t) j).symm
  rw [he, he]
  exact project_join _ _ _ _

theorem extendIndex_eq (c : CellChart B k) (z : RealSpace (n+1)) :
    project c.extendIndex z = Fin.snoc (project c.index (Fin.init z)) (z (Fin.last n)) := by
  rw [← c.extendIndex_snoc, Fin.snoc_init_self]

/-- In a band the new independent coordinate is the height. -/
def bandChart (c : CellChart B k) {lo hi : Wall n}
    (hl : ∀ f ∈ lo, ContinuousOn f B) (hh : ∀ g ∈ hi, ContinuousOn g B) :
    CellChart (band B lo hi) (k+1) := by
  let U := project c.index '' B
  let S : Set (RealSpace (k+1)) := Fin.init ⁻¹' U
  let u : RealSpace (k+1) → RealSpace n := c.decode ∘ Fin.init
  let v : RealSpace (k+1) → ℝ := fun x => x (Fin.last k)
  let z : RealSpace (k+1) → RealSpace (n+1) := fun x => Fin.snoc (u x) (v x)
  have hu : MapsTo u S B := fun _ hx => (c.back hx).1
  have hc : ContinuousOn u S := c.continuous.comp init_cont.continuousOn (fun _ h => h)
  have hv : Continuous v := continuous_apply _
  have ho : IsOpen S := c.open_image.preimage init_cont
  let T := {x ∈ S | (∀ f ∈ lo, f (u x) < v x) ∧ (∀ g ∈ hi, v x < g (u x))}
  have hT : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hs := ho.mem_nhds hx.1
    have hlo : ∀ᶠ y in 𝓝 x, ∀ f ∈ lo, f (u y) < v y := by
      cases lo with
      | none => simp
      | some f =>
        have he := ((hl f rfl).comp hc hu).continuousAt hs
        simpa using he.eventually_lt hv.continuousAt (hx.2.1 f rfl)
    have hhi : ∀ᶠ y in 𝓝 x, ∀ g ∈ hi, v y < g (u y) := by
      cases hi with
      | none => simp
      | some g =>
        have he := ((hh g rfl).comp hc hu).continuousAt hs
        simpa using hv.continuousAt.eventually_lt he (hx.2.2 g rfl)
    filter_upwards [hs, hlo, hhi] with y hy hy₁ hy₂
    exact ⟨hy, hy₁, hy₂⟩
  have hb (x : RealSpace (n+1)) (hx : x ∈ band B lo hi) : z (project c.extendIndex x) = x := by
    simp only [z, u, v, Function.comp_apply, extendIndex_eq, Fin.init_snoc, Fin.snoc_last,
      c.recover _ hx.1, Fin.snoc_init_self]
  have he : project c.extendIndex '' band B lo hi = T := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [T, S, u, v, mem_ofPred_eq, mem_preimage, Function.comp_apply,
        extendIndex_eq, Fin.init_snoc, Fin.snoc_last, c.recover _ hx.1]
      exact ⟨mem_image_of_mem _ hx.1, hx.2⟩
    · intro hy
      refine ⟨z y, ?_, ?_⟩
      · simp only [z, band, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
        exact ⟨hu hy.1, hy.2⟩
      · simp only [z, extendIndex_snoc, u, v, Function.comp_apply, (c.back hy.1).2,
          Fin.snoc_init_self]
  refine ⟨c.extendIndex, z, hb, ?_, he.symm ▸ hT⟩
  rw [he]
  exact (snoc_cont hc hv.continuousOn).mono (fun _ hx => hx.1)

end CellChart

/-- The selected coordinates are precisely the coordinates that
came from bands, in their original order. -/
theorem cell_chart (h : IsCell B) : ∃ k ≤ n, Nonempty (CellChart B k) := by
  induction h with
  | start => exact ⟨0, le_rfl, ⟨.ofOpen isOpen_univ⟩⟩
  | graph _ hf ih =>
    obtain ⟨k, hk, ⟨c⟩⟩ := ih
    exact ⟨k, by omega, ⟨c.graphChart hf.1⟩⟩
  | between _ hl hu _ ih =>
    obtain ⟨k, hk, ⟨c⟩⟩ := ih
    exact ⟨k+1, by omega, ⟨c.bandChart (fun f hf => (hl f hf).1) (fun g hg => (hu g hg).1)⟩⟩

end

end SharpLN.Presentation
