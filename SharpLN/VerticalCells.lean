module

public import SharpLN.Cells
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Sections and open bands in cylindrical decompositions (§9.3)

Every vertical cell has connected fibers and contains a continuous
section over its whole base. Consequently connectedness follows
from connectedness of the base, even with unbounded outer bands.
Restricting to a definable subcell of the base preserves shape.
-/

namespace SharpLN.Filtration

open LN Set

set_option autoImplicit false

noncomputable section

variable {n : ℕ} {B C : Set (RealSpace n)} {S : Set (RealSpace (n+1))}

/-- A vertical graph or band with continuously defined walls. -/
inductive Above (B : Set (RealSpace n)) : Set (RealSpace (n+1)) → Prop where
  | graph {f : RealSpace n → ℝ} :
      SectionOn B f → Above B (sectionGraph B f)
  | between {lo hi : Wall n} :
      (∀ f ∈ lo, SectionOn B f) → (∀ g ∈ hi, SectionOn B g) →
      (∀ f ∈ lo, ∀ g ∈ hi, ∀ x ∈ B, f x < g x) → Above B (band B lo hi)

theorem Above.cell (h : Above B S) (hc : IsCell B) : IsCell S := by
  cases h with
  | graph hf => exact .graph hc hf
  | between hl hu ho => exact .between hc hl hu ho

theorem Above.base (h : Above B S) {z : RealSpace (n+1)} (hz : z ∈ S) : Fin.init z ∈ B := by
  cases h <;> exact hz.1

private theorem snoc_continuousOn {f : RealSpace n → ℝ} (hf : ContinuousOn f B) :
    ContinuousOn (fun x => (Fin.snoc x (f x) : RealSpace (n+1))) B := by
  apply continuousOn_pi.mpr
  refine Fin.lastCases ?_ (fun i => ?_)
  · simpa only [Fin.snoc_last] using hf
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply i).continuousOn

theorem Above.exists_section (h : Above B S) :
    ∃ f : RealSpace n → ℝ, ContinuousOn f B ∧ ∀ x ∈ B, Fin.snoc x (f x) ∈ S := by
  cases h with
  | @graph f hf => exact ⟨f, hf.1, fun x hx => by simp [sectionGraph, hx]⟩
  | @between lo hi hl hu ho =>
    cases lo with
    | none =>
      cases hi with
      | none => exact ⟨fun _ => 0, continuousOn_const, fun x hx => by simp [band, hx]⟩
      | some g =>
        refine ⟨fun x => g x - 1, (hu g rfl).1.sub continuousOn_const, ?_⟩
        intro x hx
        simp [band, hx]
    | some f =>
      cases hi with
      | none =>
        refine ⟨fun x => f x + 1, (hl f rfl).1.add continuousOn_const, ?_⟩
        intro x hx
        simp [band, hx]
      | some g =>
        refine ⟨fun x => (f x + g x) / 2, ((hl f rfl).1.add (hu g rfl).1).div_const _, ?_⟩
        intro x hx
        have hh := ho f rfl g rfl x hx
        simp [band, hx]
        constructor <;> linarith

theorem Above.projection (h : Above B S) : Fin.init '' S = B := by
  obtain ⟨f, _, hf⟩ := h.exists_section
  exact Subset.antisymm (image_subset_iff.mpr (fun _ hz => h.base hz))
    (fun x hx => ⟨_, hf x hx, Fin.init_snoc _ _⟩)

theorem Above.fiber (h : Above B S) (x : RealSpace n) :
    IsPreconnected {t : ℝ | Fin.snoc x t ∈ S} := by
  apply isPreconnected_iff_ordConnected.mpr
  constructor
  intro a ha b hb t ht
  cases h with
  | graph hf =>
    simp only [mem_ofPred_eq, sectionGraph, Fin.init_snoc, Fin.snoc_last] at ha hb ⊢
    rw [ha.2, hb.2] at ht
    exact ⟨ha.1, le_antisymm ht.2 ht.1⟩
  | between hl hu ho =>
    simp only [mem_ofPred_eq, band, Fin.init_snoc, Fin.snoc_last] at ha hb ⊢
    exact ⟨ha.1, fun f hf => (ha.2.1 f hf).trans_le ht.1, fun g hg => ht.2.trans_lt (hb.2.2 g hg)⟩

private theorem snoc_continuous (x : RealSpace n) :
    Continuous (fun t : ℝ => (Fin.snoc x t : RealSpace (n+1))) := by
  apply continuous_pi
  refine Fin.lastCases ?_ (fun i => ?_)
  · simp only [Fin.snoc_last]
    exact continuous_id
  · simp only [Fin.snoc_castSucc]
    exact continuous_const

theorem Above.connected (h : Above B S) (hB : IsConnected B) : IsConnected S := by
  obtain ⟨f, hf, hsub⟩ := h.exists_section
  let g (x : RealSpace n) : RealSpace (n+1) := Fin.snoc x (f x)
  have hc : IsConnected (g '' B) := hB.image _ (snoc_continuousOn hf)
  have hs : g '' B ⊆ S := image_subset_iff.mpr hsub
  obtain ⟨z, hz⟩ := hc.1
  refine ⟨⟨z, hs hz⟩, isPreconnected_of_forall z ?_⟩
  intro y hy
  let x := Fin.init y
  let t (a : ℝ) : RealSpace (n+1) := Fin.snoc x a
  let T := t '' (t ⁻¹' S)
  have hx : x ∈ B := h.base hy
  have hT : IsPreconnected T := (h.fiber x).image t (snoc_continuous x).continuousOn
  have he : (g '' B ∩ T).Nonempty := ⟨g x, mem_image_of_mem _ hx, f x, hsub x hx, rfl⟩
  have hy' : y ∈ T := by
    refine ⟨y (Fin.last _), ?_, Fin.snoc_init_self _⟩
    change Fin.snoc (Fin.init y) (y (Fin.last _)) ∈ S
    rwa [Fin.snoc_init_self]
  exact ⟨g '' B ∪ T, union_subset hs (image_preimage_subset _ _), Or.inl hz, Or.inr hy',
    IsPreconnected.union' he hc.2 hT⟩

theorem IsCell.connected {n : ℕ} {S : Set (RealSpace n)} (h : IsCell S) : IsConnected S := by
  induction h with
  | start => exact isConnected_univ
  | graph _ hf ih => exact (Above.graph hf).connected ih
  | between _ hl hu ho ih => exact (Above.between hl hu ho).connected ih

theorem SectionOn.restrict {f : RealSpace n → ℝ} (h : SectionOn B f)
    (hs : C ⊆ B) (hc : Definable C) : SectionOn C f := by
  refine ⟨h.1.mono hs, ?_⟩
  have he : sectionGraph C f = sectionGraph B f ∩ Fin.init ⁻¹' C := by
    ext z
    exact ⟨fun hz => ⟨⟨hs hz.1, hz.2⟩, hz.1⟩, fun hz => ⟨hz.2, hz.1.2⟩⟩
  rw [he]
  obtain ⟨_, _, hx⟩ := h.2
  obtain ⟨_, _, hy⟩ := hc
  exact ⟨_, _, hx.inter hy.last⟩

theorem Above.restrict (h : Above B S) (hs : C ⊆ B) (hc : Definable C) :
    Above C (S ∩ Fin.init ⁻¹' C) := by
  cases h with
  | @graph f hf =>
    have he : sectionGraph B f ∩ Fin.init ⁻¹' C = sectionGraph C f := by
      ext z
      exact ⟨fun hz => ⟨hz.2, hz.1.2⟩, fun hz => ⟨⟨hs hz.1, hz.2⟩, hz.1⟩⟩
    rw [he]
    exact .graph (hf.restrict hs hc)
  | @between lo hi hl hu ho =>
    have he : band B lo hi ∩ Fin.init ⁻¹' C = band C lo hi := by
      ext z
      exact ⟨fun hz => ⟨hz.2, hz.1.2⟩, fun hz => ⟨⟨hs hz.1, hz.2⟩, hz.1⟩⟩
    rw [he]
    exact .between (fun f hf => (hl f hf).restrict hs hc)
      (fun g hg => (hu g hg).restrict hs hc) (fun f hf g hg x hx => ho f hf g hg x (hs hx))

end

end SharpLN.Filtration
