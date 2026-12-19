module

public import SharpPfaffian.Geometry.Charges
public import SharpPfaffian.Geometry.RelativeWalls
public import SharpPfaffian.Extension.Criterion

@[expose] public section

/-!
# A relative extension by regular triangular systems

The two base inputs are a smooth partition with controlled
kernel labels and a component bound in the base. A separate
locally closed cover bound is used only for retaining the
base predicates. It can be obtained from a sharp base.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set Presentation.CompactInduction

set_option autoImplicit false

noncomputable section

variable {A L T : Assignment} {u q e v r w s H : ℕ → ℕ}

/-- The three geometric inputs to the compact presentation theorem.
Format bounds here do not involve the base component exponent. -/
theorem stage_data (b : BaseGeometry A u q) (c : BasePieces A v r)
    (i : Inputs A T w s) (h : BaseBound A e) (hq : Monotone q) (he : Monotone e)
    (ha : ∀ n X F D, Cost A n X F D → n ≤ F) (hz : Extension.TrivialAtZero (Cost A)) :
    let R := RelativeBlocks A
    let E := atSource (relativePower u q e)
    SourceEstimate R E ∧ LiftedStrata R (wallFormat u) (wallExponent q) ∧
      Extension.Charges (adjoin A T) R (fun F => inputFormat v F + inputFormat w F)
        (fun F => inputExponent E v r F + inputExponent E w s F) := by
  have src := b.sources h hq he
  exact ⟨src,b.lifted,charges_adjoin (c.charges src ha hz) (i.charges src)⟩

theorem effective_stage (h : Extension.Sharp L A H) (pH : Primrec H)
    (b : BaseGeometry A u q) (pu : Primrec u) (pq : Primrec q) (hu : Monotone u) (hq : Monotone q)
    (i : Inputs A T w s) (pw : Primrec w) (ps : Primrec s) (hw : Monotone w) (hs : Monotone s) :
    Extension.Effective (adjoin A T) := by
  let e := fun F => 2*H F
  have pe : Primrec e := Primrec.nat_mul.comp (.const 2) pH
  have he : Monotone e := fun _ _ hi => Nat.mul_le_mul_left _ (h.mono hi)
  have hb : BaseBound A e := fun _ _ _ _ hx => h.components hx
  obtain ⟨src,lift,ch⟩ := stage_data b (pieces_of_sharp h) i hb hq he h.arity h.zero
  let E := atSource (relativePower u q e)
  have pE := atSource_primrec (relativePower_primrec pu pq pe)
  have mE := atSource_mono (relativePower_mono hu hq he)
  have walls := walls_of_lifted_strata src lift mE (wallFormat_mono hu) (wallExponent_mono hq)
  have pW := wallTotal_primrec (major_primrec pE (wallFormat_primrec pu) (wallExponent_primrec pq))
  have mW := wallTotal_mono (major_mono mE (wallFormat_mono hu) (wallExponent_mono hq))
  let G := fun F => inputFormat H F + inputFormat w F + (inputExponent E H e F + inputExponent E w s F)
  have pG : Primrec G := Primrec.nat_add.comp
    (Primrec.nat_add.comp (inputFormat_primrec pH) (inputFormat_primrec pw))
    (Primrec.nat_add.comp (inputExponent_primrec pE pH pe) (inputExponent_primrec pE pw ps))
  have mG : Monotone G := fun _ _ hx => Nat.add_le_add
    (Nat.add_le_add (inputFormat_mono h.mono hx) (inputFormat_mono hw hx))
    (Nat.add_le_add (inputExponent_mono mE h.mono he hx) (inputExponent_mono mE hw hs hx))
  have hG : Extension.Charges (adjoin A T) (RelativeBlocks A) G G :=
    ch.grow (fun _ => Nat.le_add_right _ _) (fun _ => Nat.le_add_left _ _)
  exact Extension.effective_of_walls src walls hG pE pW pW pG mE mW mW mG

theorem regular_extension (h : Extension.Sharp L A H) (pH : Primrec H)
    (b : BaseGeometry A u q) (pu : Primrec u) (pq : Primrec q) (hu : Monotone u) (hq : Monotone q) :
    Extension.Effective (adjoin A (RegularGraphs A)) :=
  effective_stage h pH b pu pq hu hq regular_inputs (padded_primrec .id) (padded_primrec .id)
    (padded_mono monotone_id) (padded_mono monotone_id)

end
end SharpLN.Triangular
