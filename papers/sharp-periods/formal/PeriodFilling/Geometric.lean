module

public import PeriodFilling.Atlas

@[expose] public section

/-!
# Estimating finite simplicial chains using the vertices that occur
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

namespace Atlas

variable {N : Budget} {p n : ℕ} {X : Type} [TopologicalSpace X] {β : Type}
  {u : X → Vector β} (A : Atlas N p u)

def vertices := A.faces.biUnion id

theorem vertex_count : Fits N (p+1) A.vertices.card :=
  collection_count _ _ A.size (fun F hF => (A.short F hF).fits p)

theorem includes {i : A.α} (h : vertex i ∈ A.K) : i ∈ A.vertices := by
  refine Finset.mem_biUnion.mpr ⟨_,A.covers _ h,?_⟩
  simp [vertex]

def geometricList (n : ℕ) : Finset (Simp (Vector A.α) n) :=
  Finset.univ.image (fun v : Fin (n+1) → ↥A.vertices => affine (fun i => vertex (v i).val))

theorem geometric_count (hn : Short N (n+1)) : Fits N (p+2) (A.geometricList n).card := by
  refine (A.vertex_count.power hn.room).down (Finset.card_image_le.trans ?_)
  simp

theorem geometric_mem {σ : Simp (Vector A.α) n} (h : σ ∈ finiteIn A.K n) : σ ∈ A.geometricList n := by
  obtain ⟨⟨v,rfl⟩,hv⟩ := h
  have h (i) : v i ∈ A.vertices := A.includes (by simpa using hv (.single i))
  exact Finset.mem_image.mpr ⟨fun i => ⟨v i,h i⟩,Finset.mem_univ _,rfl⟩

theorem finite_count (hn : Short N (n+1)) {c : Chain (Vector A.α) n}
    (h : c ∈ supports (finiteIn A.K n)) : Fits N (p+2) c.support.card :=
  (A.geometric_count hn).down (Finset.card_le_card (fun _ hi => A.geometric_mem (h hi)))

theorem geometric_price [Fintype β] (hn : Short N (n+1)) (hb : Short N (Fintype.card β))
    {σ : Simp A.K n} (h : σ ∈ pieces A.K n) : Priced N (p+8) (u ∘ A.map ∘ σ) := by
  let F := support (σ (Chains.center n)).val
  have hs := (own_hull h).2
  apply A.ambient_price (F := F) (A.covers _ (σ _).property) hs _ le_rfl hn hb
  obtain ⟨v,hv⟩ := h
  change affine _ = (incl A.K).comp σ at hv
  change Priced N (p+3) (cut F ∘ ((incl A.K).comp σ))
  rw [← hv,cut_affine]
  exact affine_price _ (hn.fits p)

theorem finite_cost [Fintype β] (hn : Short N (n+1)) (hb : Short N (Fintype.card β))
    {c : Chain A.K n} (h : c ∈ supports (pieces A.K n)) : Cost N (p+8) (u ∘ A.map) c := by
  have h₁ := A.finite_count hn (map_finite h)
  have he : (mapping (incl A.K) n c).support.card = c.support.card :=
    faithful_count (fun _ _ hh => ContinuousMap.ext (fun x => Subtype.val_injective (DFunLike.congr_fun hh x))) _
  rw [he] at h₁
  exact ⟨h₁.widen (by omega),fun σ hσ => A.geometric_price hn hb (h hσ)⟩

end Atlas
end SharpPeriods.Filling
