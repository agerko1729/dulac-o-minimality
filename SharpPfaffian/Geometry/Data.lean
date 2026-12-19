module

public import SharpPfaffian.Geometry.Stage
public import SharpPfaffian.Geometry.SeparatedWalls

@[expose] public section

/-!
# Common input bounds for the compact presentation criterion

Keep one format function and one exponent function for
component counts, wall envelopes and the charged predicates.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Set

set_option autoImplicit false

noncomputable section

variable {A L : Assignment} {R : Blocks} {E U V u q v r w s : ℕ → ℕ}

structure PresentationData (L : Assignment) (R : Blocks) (U V : ℕ → ℕ) : Prop where
  source : SourceEstimate R V
  walls : PrimitiveWalls R U V
  charges : Charges L R U V

theorem source_grow (src : SourceEstimate R E) (h : ∀ F, E F ≤ V F) : SourceEstimate R V :=
  fun _ _ F D hx => (src _ _ _ _ hx).trans (Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) (h F)))

theorem wall_grow (hs : PrimitiveWalls R u v) (hu : ∀ F, u F ≤ U F) (hv : ∀ F, v F ≤ V F) :
    PrimitiveWalls R U V := by
  intro n F D K h
  obtain ⟨W,Z,p,t⟩ := hs n F D K h
  have hD : (D+2)^v F ≤ (D+2)^V F := Nat.pow_le_pow_right (by omega) (hv F)
  exact ⟨W,Z,⟨p.covers,p.boundW,p.boundZ,family_mono (hu F) hD p.costW,
    family_mono (hu F) hD p.costZ,p.nullW,p.nullZ⟩,t⟩

theorem PresentationData.grow (h : PresentationData L R u v)
    (hu : ∀ F, u F ≤ U F) (hv : ∀ F, v F ≤ V F) : PresentationData L R U V :=
  ⟨source_grow h.source hv,wall_grow h.walls hu hv,h.charges.grow hu hv⟩

def dataFormat (u v w : ℕ → ℕ) (F : ℕ) :=
  envelopeFormat (wallFormat u) F + (inputFormat v F + inputFormat w F)

def dataExponent (u q v r w s H : ℕ → ℕ) (F : ℕ) :=
  let E := atSource (relativePower u q (fun G => 2*H G))
  E F + envelopeExponent E (wallFormat u) (wallExponent q) F +
    (inputExponent E v r F + inputExponent E w s F)

theorem dataFormat_primrec (pu : Primrec u) (pv : Primrec v) (pw : Primrec w) :
    Primrec (dataFormat u v w) :=
  Primrec.nat_add.comp (envelopeFormat_primrec (wallFormat_primrec pu))
    (Primrec.nat_add.comp (inputFormat_primrec pv) (inputFormat_primrec pw))

theorem dataFormat_mono (mu : Monotone u) (mv : Monotone v) (mw : Monotone w) :
    Monotone (dataFormat u v w) :=
  fun _ _ h => Nat.add_le_add (envelopeFormat_mono (wallFormat_mono mu) h)
    (Nat.add_le_add (inputFormat_mono mv h) (inputFormat_mono mw h))

theorem relative_data {T : Assignment} {H : ℕ → ℕ} (sharp : Sharp L A H)
    (b : BaseGeometry A u q) (c : BasePieces A v r) (i : Inputs A T w s) (hq : Monotone q) :
    PresentationData (adjoin A T) (RelativeBlocks A) (dataFormat u v w) (dataExponent u q v r w s H) := by
  have he : Monotone (fun F => 2*H F) := fun _ _ hi => Nat.mul_le_mul_left _ (sharp.mono hi)
  have hb : BaseBound A (fun F => 2*H F) := fun _ _ _ _ hx => sharp.components hx
  obtain ⟨src,lift,ch⟩ := stage_data b c i hb hq he sharp.arity sharp.zero
  exact ⟨source_grow src (fun _ => (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    wall_grow (lift.walls src) (fun _ => Nat.le_add_right _ _)
      (fun _ => (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)),
    ch.grow (fun _ => Nat.le_add_left _ _) (fun _ => Nat.le_add_left _ _)⟩

end
end SharpLN.Triangular
