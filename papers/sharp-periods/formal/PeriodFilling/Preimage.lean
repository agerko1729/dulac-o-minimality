module

public import PeriodFilling.Atlas
public import PeriodFilling.Adapted

@[expose] public section

/-!
# Pullbacks of individual faces in bounded coordinates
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

variable {N : Budget} {p q n : ℕ} {X : Type} [TopologicalSpace X] {β : Type}
  {u : X → Vector β} (A : Atlas N p u) {F : Finset A.α}

def pre (σ : Simp A.K n) (F : Finset A.α) := {x | (σ x).val ∈ hull F}

theorem pre_compact (σ : Simp A.K n) (F : Finset A.α) : IsCompact (A.pre σ F) :=
  ((hull_closed F).preimage (continuous_subtype_val.comp σ.continuous)).isCompact

theorem pre_price [Fintype β] {σ : Simp A.K n} (hF : F ∈ A.faces)
    (h : Priced N q (u ∘ A.map ∘ σ)) (hp : p+3 ≤ q)
    (hn : Short N (n+1)) (hb : Short N (Fintype.card β)) :
    Low N (q+8) (· ∈ coordinates n '' A.pre σ F) := by
  have hf := A.short F hF
  have ht := h.compose ((A.tile_binary hF).flip.widen hp) (by simpa using hn) hb (by simpa using hf)
  have he := ht.test (LinearSlot.copy (Copy.left (n+1) (Fintype.card ↥F))) (variable_slot (n+1) ↥F)
  have hk : n+1+Fintype.card ↥F ≤ 16*(N.dimension+1) := by
    rw [Fintype.card_coe]
    unfold Short at hn hf
    omega
  have hh := hide (Q := fun x w => ∃ y, relation (u ∘ A.map ∘ σ) x y ∧ A.tile F w y) hk he
  refine hh.iff (fun x => ?_)
  constructor
  · rintro ⟨w,_,⟨z,hz,rfl⟩,hw⟩
    exact ⟨z,((A.tile_iff hF w (σ z)).mp hw).1,hz.symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,_,⟨z,rfl,rfl⟩,(A.tile_iff hF _ (σ z)).mpr ⟨hz,rfl⟩⟩

end Atlas

variable {n q : ℕ} {N : Budget}

theorem coord_range : range (coordinates n) = std (Fin (n+1)) := by
  ext x
  exact ⟨fun ⟨z,hz⟩ => hz ▸ Stokes.coord_mem z,fun h => by
    obtain ⟨z,hz⟩ := Stokes.coord_exists x h
    exact ⟨z,hz.symm⟩⟩

theorem coord_low (h : Short N (n+1)) : Low N (q+2) (· ∈ range (coordinates n)) := by
  rw [coord_range]
  exact std_low (fun i => Rep.var i) (by simpa using h.fits q)

theorem zero_compact (i : Fin (n+1)) : IsCompact (zeroFace i) :=
  (isClosed_eq (continuous_weights i) continuous_const).isCompact

theorem zero_low (h : Short N (n+1)) (i : Fin (n+1)) :
    Low N (q+3) (· ∈ coordinates n '' zeroFace i) := by
  have hg := Low.eq (Rep.var i) (Rep.const 0 1) (one_le_height N (q+1))
  refine ((coord_low h).both hg).iff (fun _ => ?_)
  exact ⟨fun ⟨⟨x,hx⟩,hh⟩ => ⟨x,(congrFun hx i).trans hh,hx⟩,
    fun ⟨x,hh,hx⟩ => ⟨⟨x,hx⟩,(congrFun hx i).symm.trans hh⟩⟩
end SharpPeriods.Filling
