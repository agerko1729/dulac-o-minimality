module

public import SharpLN.StateModels
public import SharpLN.ContactRanks
public import SharpLN.ContactPrices
public import SharpLN.PatchSupports
public import SharpLN.ChartCriterion

@[expose] public section

/-!
# Rank strata for normalized LN and exponential graphs (§6)

The costs of the rank partition are obtained by polynomial
elimination on the ambient support. No analytic component
estimate or definability of an auxiliary limit is needed
for this partition.
-/

namespace SharpLN.Presentation

open LN Filtration Set ContactModel Annular

set_option autoImplicit false

noncomputable section

/-- The local geometric input for products of normalized
chain states and unrestricted exponential graphs. -/
theorem chart_strata : RankStrata ChartBlocks id stratumPower := by
  classical
  intro n m F D S hS e
  have h := hS
  obtain ⟨hm,W,H,b,f,d,c,L,hp,_,hf,hd,_,hW,hL,he⟩ := h
  obtain ⟨P⟩ := hp.chart_model
  let C := (D+F+1+2)^patchPower m
  let M := (D+2)^stratumPower F
  have hL' : Signs (L : Set (RealSpace m)) D := hL.mono (by omega)
  obtain ⟨a,ha,T,hT,hc⟩ := P.colored hW (hL'.mono (show D ≤ D+F+1 by omega)) (by omega) (by omega)
  have hi (i : Fin a) : (T i).source ⊆ L := hT.symm ▸ subset_iUnion (fun j => (T j).source) i
  obtain ⟨h₁,h₂⟩ := stratum_cost hm D
  have hs (i : Fin a) : ∃ Q : RankStratum ChartBlocks e F M, Q.carrier = (T i).source ∩ H := by
    obtain ⟨K,g,hK,hg,hg'⟩ := patch_support S L hS hL' he (T i) (hi i) h₁ h₂
    exact P.rank_stratum (T i) e ((hi i).trans hW) (hc i) hK hg hg'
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

/-- The sharp filtration and sharp cylindrical cell
decomposition follow from the ordinary complex
regular-zero count alone. -/
theorem effective_of_ordinary {E : ℕ → ℕ} (h : OrdinaryEstimate E) (pe : Primrec E) :
    EffectiveLNExp :=
  effective_of_chart_strata h chart_strata pe .id stratumPower_primrec monotone_id stratumPower_mono

end

end SharpLN.Presentation
