module

public import SharpPfaffian.Smooth.Descent
public import SharpPfaffian.Smooth.DenseSmooth
public import SharpPfaffian.Geometry.Stage

@[expose] public section

/-!
# Uniform base geometry in every sharp structure

The cost bounds here are absolute functions of the input format.
The cell bound of the given structure is used qualitatively to
justify each descent. Regular triangular graph extensions therefore
apply to arbitrary sharp bases with no smoothness axiom on the base.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Triangular

namespace Smooth

variable {m F D : ℕ} {W S : Set (RealSpace m)} {P : Model W}
variable {L A : Assignment} {H : ℕ → ℕ}

/-- No compactness assumption on the base test. -/
theorem stratify (h : Sharp L A H) (hs : S ⊆ W) (hc : Cost A m S F D)
    (hr : Kernels A P (2*F) D) :
    ∃ s : Finset (Patch P), s.card ≤ (D+2)^partitionRate F ∧ S = (⋃ T ∈ s, T.source) ∧
      ∀ T ∈ s, controlled A (partitionRate F) ((D+2)^partitionRate F) T := by
  have hm := h.arity _ _ _ _ hc
  obtain ⟨s, hcnt, he, hp⟩ := partition h hs (hc.enlarge (show F ≤ 2*F by omega) le_rfl)
    (by omega) hr le_rfl (small_top S)
  have hh := Nat.mul_le_mul (Nat.add_le_add_right hm 1) (gain_mono hm)
  have hge := gain_ge F
  have hd := (Nat.pow_le_pow_left (gain_mono hm) (m+1)).trans
    (Nat.pow_le_pow_right (by omega : 0 < gain F) (Nat.add_le_add_right hm 1))
  have hfmt : 2*F+(m+1)*gain m ≤ partitionRate F := by unfold partitionRate; omega
  have hdeg : (D+1)*gain m^(m+1) ≤ (D+2)^partitionRate F := by
    refine (Nat.le_add_right _ 2).trans ((linear_power D (gain m^(m+1))).trans ?_)
    exact Nat.pow_le_pow_right (by omega) (by unfold partitionRate; omega)
  have hu := Arity.index_le_power (by omega : 2 ≤ D+2) (partitionRate F)
  exact ⟨s, by omega, he, fun T hT => controlled_mono (hp T hT) hfmt hdeg⟩

theorem baseGeometry (h : Sharp L A H) : BaseGeometry A partitionRate partitionRate := by
  intro m F D W P K _ hk hc hr
  exact stratify h hk hc (hr.mono (by omega) le_rfl)

theorem basePieces (h : Sharp L A H) : BasePieces A partitionRate partitionRate := by
  classical
  intro m X F D hc
  have hm := h.arity _ _ _ _ hc
  obtain ⟨s, hcnt, he, hp⟩ := stratify h subset_rfl hc (zero_kernels (W := X) (by omega))
  refine ⟨s.image Patch.source, Finset.card_image_le.trans hcnt, ?_, ?_⟩
  · ext y
    simp only [mem_iUnion, Finset.mem_image]
    constructor
    · intro hy
      obtain ⟨T, hT, hh⟩ := mem_iUnion₂.mp (he ▸ hy)
      exact ⟨T.source, ⟨T, hT, rfl⟩, hh⟩
    · rintro ⟨_, ⟨T, hT, rfl⟩, hy⟩
      exact T.subset hy
  · intro Y hY
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hY
    exact hp T hT

end Smooth

/-- Sharpness of regular triangular graph extensions, with base data
charged in the true sharp filtration of the preceding expansion. -/
theorem Sharp.regular_extension {L A : Assignment} {H : ℕ → ℕ}
    (h : Sharp L A H) (ph : Primrec H) :
    Effective (adjoin A (RegularGraphs A)) :=
  Triangular.regular_extension h ph (Smooth.baseGeometry h)
    Smooth.partitionRate_primrec Smooth.partitionRate_primrec
    Smooth.partitionRate_mono Smooth.partitionRate_mono

end SharpLN.Extension
