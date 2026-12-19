module

public import SharpPfaffian.Geometry.SignEstimate
public import SharpPfaffian.Geometry.Ranks

@[expose] public section

/-!
# Source and projection bounds for regular triangular blocks

The simultaneous rank partition used in the component induction
also gives the projection strata of `SharpLN.ChartGeometry`.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set

set_option autoImplicit false

noncomputable section

theorem sign_strata : RankStrata SignBlocks id stratumPower := by
  classical
  intro n m F D S hS e
  have h := hS
  obtain ⟨hm,W,H,b,f,d,c,L,hp,_,hf,hd,_,hW,hL,he⟩ := h
  obtain ⟨P,hk,rfl⟩ := product_model hp
  let C := (D+F+1+2)^patchPower m
  let M := (D+2)^stratumPower F
  have hL' : Signs (L : Set (RealSpace m)) D := hL.mono (by omega)
  obtain ⟨a,ha,T,hT,hc⟩ := colored P hk hW (hL'.mono (show D ≤ D+F+1 by omega)) (by omega) (by omega)
  have hi (i : Fin a) : (T i).source ⊆ L := hT.symm ▸ subset_iUnion (fun j => (T j).source) i
  obtain ⟨h₁,h₂⟩ := stratum_cost hm D
  have hs (i : Fin a) : ∃ Q : RankStratum SignBlocks e F M, Q.carrier = (T i).source ∩ P.locus m := by
    obtain ⟨K,g,hK,hg,hg'⟩ := patch_support S L hS hL' he (T i) (hi i) h₁ h₂
    exact (signPatch P (T i) ((hi i).trans hW) (hc i)).rank_stratum le_rfl e hK hg hg'
  choose Q hQ using hs
  have h₃ : C ≤ M := (Nat.le_add_left C m).trans ((Nat.le_add_left _ D).trans h₁)
  refine ⟨Finset.univ.image Q,Finset.card_image_le.trans ?_,?_⟩
  · simpa only [Finset.card_univ,Fintype.card_fin] using ha.trans h₃
  · rw [he,hT]
    ext x
    constructor
    · rintro ⟨hx,hH⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨Q i,Finset.mem_image_of_mem _ (Finset.mem_univ i),by rw [hQ]; exact ⟨hi,hH⟩⟩
    · intro hx
      obtain ⟨Q',hQ',hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hQ'
      rw [hQ] at hx
      exact ⟨mem_iUnion_of_mem i hx.1,hx.2⟩

theorem sign_projection_strata : ProjectionStrata SignBlocks id stratumPower := sign_strata.projections

theorem effective_sign_blocks :
    ∃ E U V, Primrec E ∧ Primrec U ∧ Primrec V ∧ Monotone E ∧ Monotone U ∧ Monotone V ∧
      SourceEstimate SignBlocks E ∧ ProjectionStrata SignBlocks U V :=
  ⟨signPower,id,stratumPower,signPower_primrec,.id,stratumPower_primrec,
    signPower_mono,monotone_id,stratumPower_mono,sign_sources,sign_projection_strata⟩

end
end SharpLN.Triangular
