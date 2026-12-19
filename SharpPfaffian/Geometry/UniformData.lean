module

public import SharpPfaffian.Geometry.GeometryRates

@[expose] public section

/-!
# Uniform input estimates for a scalar stage

The smooth partition, locally closed cover and generic
differentiability estimates may use three different pairs
of universal functions.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Set

set_option autoImplicit false

noncomputable section

/-- A pair of bounds fixed independently of the preceding
component estimate. -/
structure Parameters where
  format : ℕ → ℕ
  exponent : ℕ → ℕ
  pf : Primrec format
  pe : Primrec exponent
  mf : Monotone format
  me : Monotone exponent

structure ScalarBase (A : Assignment) (b c d : Parameters) : Prop where
  geometry : BaseGeometry A b.format b.exponent
  pieces : BasePieces A c.format c.exponent
  smooth : DenseSmooth A d.format d.exponent

/-- Uniform form of the compact-presentation implication.
One input consists of rates allowed to query the preceding
component bound at independently fixed formats. -/
def CellTransfer : Prop :=
  ∀ (U : ℕ → ℕ) (V : Rate), Primrec U → Monotone U → Controlled V →
    ∃ (u : ℕ → ℕ) (e : Rate), Primrec u ∧ Monotone u ∧ Controlled e ∧
      ∀ (L : Assignment) (R : Blocks) (H : ℕ → ℕ), Monotone H → PresentationData L R U (V H) →
        CellEstimate (Cost (Seed L R)) (e H) u ∧ Tabulates (Seed L R) R u (e H)

theorem scalar_data (transfer : CellTransfer) (b c d : Parameters) :
    ∃ (u : ℕ → ℕ) (e : Rate), Primrec u ∧ Monotone u ∧ Controlled e ∧
      ∀ (L A T : Assignment) (H : ℕ → ℕ), Sharp L A H → ScalarBase A b c d →
        (∀ n X F D, T n X F D → ScalarGraphs A n X F D) →
        PresentationData (adjoin A T) (RelativeBlocks A) u (e H) := by
  let U := dataFormat b.format c.format (padded id)
  let V := dataExponent b.format b.exponent c.format c.exponent (padded id) (padded id)
  have pi := padded_primrec Primrec.id
  have mi := padded_mono monotone_id
  have pu : Primrec U := dataFormat_primrec b.pf c.pf pi
  have mu : Monotone U := dataFormat_mono b.mf c.mf mi
  have hv : Controlled V := Controlled.data b.pf b.pe c.pf c.pe pi pi b.mf b.me c.mf c.me mi mi
  obtain ⟨w,r,pw,mw,hr,ht⟩ := transfer U V pu mu hv
  let F := fun n => U n + scalarFormat d.format w n
  let E := fun h n => V h n + scalarExponent d.format d.exponent w (r h) n
  refine ⟨F,E,Primrec.nat_add.comp pu (scalarFormat_primrec d.pf pw),?_,
    hv.add (hr.scalar d.pf d.pe pw d.mf d.me mw),?_⟩
  · exact fun _ _ h => Nat.add_le_add (mu h) (scalarFormat_mono d.mf mw h)
  intro L A T H h g hT
  have a := relative_data h g.geometry g.pieces regular_inputs b.me
  obtain ⟨cells,tab⟩ := ht _ _ H h.mono a
  have hx := scalar_charges g.smooth a.charges cells tab
  have hb : Charges (Cost A) (RelativeBlocks A) U (V H) :=
    charges_subfamily (fun _ _ _ _ h => Or.inl h) a.charges
  have hi := charges_adjoin hb (charges_subfamily hT hx)
  exact ⟨source_grow a.source (fun _ => Nat.le_add_right _ _),
    wall_grow a.walls (fun _ => Nat.le_add_right _ _) (fun _ => Nat.le_add_right _ _),hi⟩

end
end SharpLN.Triangular
