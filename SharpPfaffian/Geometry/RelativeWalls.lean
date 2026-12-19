module

public import SharpPfaffian.Geometry.LiftedPatch

@[expose] public section

/-!
# Walls for graph products over a costed base

All wall costs, including the format of the lifted support,
are explicit functions of the two base partition bounds.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set

set_option autoImplicit false

noncomputable section

variable {A : Assignment} {u q : ℕ → ℕ}

def wallFormat (u : ℕ → ℕ) := padded u ∘ startFormat

def wallExponent (q : ℕ → ℕ) := atSource (padded q)

theorem wallFormat_primrec (hu : Primrec u) : Primrec (wallFormat u) :=
  (padded_primrec hu).comp startFormat_primrec

theorem wallExponent_primrec (hq : Primrec q) : Primrec (wallExponent q) :=
  atSource_primrec (padded_primrec hq)

theorem wallFormat_mono (hu : Monotone u) : Monotone (wallFormat u) :=
  (padded_mono hu).comp startFormat_mono

theorem wallExponent_mono (hq : Monotone q) : Monotone (wallExponent q) :=
  atSource_mono (padded_mono hq)

theorem BaseGeometry.lifted (h : BaseGeometry A u q) :
    LiftedStrata (RelativeBlocks A) (wallFormat u) (wallExponent q) := by
  classical
  intro n m F D X hx e
  obtain ⟨W,P,K,d,hd,hw,⟨hm,hr,hc⟩,he⟩ := source_model hx
  let G := startFormat F
  let H := wallFormat u F
  let M := (D+2)^wallExponent q F
  have hb : (d+2)^padded q G ≤ M := atSource_le _ hd
  have hp := padding q G d
  obtain ⟨s,hs,hK,hT⟩ := h _ G d _ P K hm hw hc hr
  have hi (T : Patch P) (ht : T ∈ s) : T.source ⊆ K := by
    rw [hK]
    exact subset_iUnion₂_of_subset T ht subset_rfl
  have hsub (T : Patch P) (ht : T ∈ s) : T.carrier m ⊆ X := by
    rw [he]; exact inter_subset_inter_left _ (hi T ht)
  let t := s.filter fun T => T.dimension m ≤ n
  have hwall (T : t) : ∃ Q : WallStratum (RelativeBlocks A) (liftIndex e) H M,
      Fin.init '' Q.carrier = T.val.carrier m := by
    obtain ⟨ht,hdim⟩ := Finset.mem_filter.mp T.prop
    obtain ⟨hl,hA⟩ := hT _ ht
    obtain ⟨f,S,hf,hS,he⟩ := T.val.lifted_patch hw (hi _ ht) hm hr hA hl
    exact T.val.lifted_wall e hdim hf S (sources_mono hS le_rfl hb) (by omega) he
  choose Q hQ using hwall
  refine ⟨t.attach.image Q,Finset.card_image_le.trans ?_,?_,?_⟩
  · rw [Finset.card_attach]
    exact ((Finset.card_filter_le _ _).trans hs).trans (show (d+2)^q G ≤ M by omega)
  · intro Y hY
    obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hY
    rw [hQ]
    exact hsub _ (Finset.mem_filter.mp T.prop).1
  · intro z hz
    have hh : z ∈ (K : Set (RealSpace m)) ∩ P.locus m := he ▸ hz
    obtain ⟨T,ht,hz⟩ := mem_iUnion₂.mp (hK ▸ hh.1)
    have hz' : z ∈ T.carrier m := ⟨hz,hh.2⟩
    rcases lt_or_ge n (T.dimension m) with hd | hd
    · exact .inl ((T.regular le_rfl e hd hz').mono (hsub T ht))
    · let Z : t := ⟨T,Finset.mem_filter.mpr ⟨ht,hd⟩⟩
      exact .inr ⟨Q Z,Finset.mem_image_of_mem _ (Finset.mem_attach t Z),by rw [hQ]; exact hz'⟩

end
end SharpLN.Triangular
