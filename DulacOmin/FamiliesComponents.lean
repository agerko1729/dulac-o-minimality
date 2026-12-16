module

public import DulacOmin.FamiliesDefinable
public import DulacOmin.FamiliesTopology

@[expose] public section

/-! # Selecting a definable union of components -/

noncomputable section
open Set Filter Topology Hilbert16.Interior.Bridge
namespace DulacOmin

/-- The finite definable components conclusion of o-minimal cell decomposition. -/
def ComponentTheorem (T : Set Atom) : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set X}, Definable T S →
    (connectedComponentIn S '' S).Finite ∧ ∀ x ∈ S, Definable T (connectedComponentIn S x)

theorem Definable.clopen {T : Set Atom} {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S U : Set X} (hs : Definable T S) (hc : ComponentTheorem T)
    (hu : U ⊆ S) (h : IsClopen {v : S | (v : X) ∈ U}) : Definable T U := by
  let C := connectedComponentIn S '' U
  obtain ⟨hf, hd⟩ := hc hs
  have : Finite C := (hf.subset (image_mono hu)).to_subtype
  have he : U = ⋃ c : C, (c : Set X) := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion_of_mem (⟨connectedComponentIn S x, x, hx, rfl⟩ : C)
        (mem_connectedComponentIn (hu hx))
    intro hx
    obtain ⟨⟨_, y, hy, rfl⟩, hx⟩ := mem_iUnion.mp hx
    change x ∈ connectedComponentIn S y at hx
    rw [connectedComponentIn_eq_image (hu hy)] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact h.connectedComponent_subset (x := ⟨y, hu hy⟩) hy hw
  rw [he]
  apply Definable.finite_iUnion
  rintro ⟨_, x, hx, rfl⟩
  exact hd _ (hu hx)

/-- In a space with finitely many components the component of a point
is a relative neighborhood of that point. -/
theorem component_near {X : Type} [TopologicalSpace X] {S : Set X}
    (hf : (connectedComponentIn S '' S).Finite) {x : X} (hx : x ∈ S) :
    ∀ᶠ y in 𝓝[S] x, y ∈ connectedComponentIn S x := by
  let C := connectedComponentIn S '' S
  have : Finite C := hf.to_subtype
  rw [nhdsWithin_eq_map_subtype_coe hx, eventually_map]
  have h : ∀ᶠ y : S in 𝓝 ⟨x, hx⟩, ∀ c : C, (y : X) ∈ c.val → c.val = connectedComponentIn S x := by
    apply eventually_all.mpr
    rintro ⟨_, w, hw, rfl⟩
    by_cases hm : x ∈ connectedComponentIn S w
    · exact .of_forall fun _ _ => connectedComponentIn_eq hm
    have hn : (⟨x, hx⟩ : S) ∉ connectedComponent (⟨w, hw⟩ : S) := by
      intro he
      rw [connectedComponentIn_eq_image hw] at hm
      exact hm ⟨_, he, rfl⟩
    filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds hn] with y hy hh
    change (y : X) ∈ connectedComponentIn S w at hh
    rw [connectedComponentIn_eq_image hw] at hh
    obtain ⟨z, hz, he⟩ := hh
    exact (hy ((Subtype.ext he : z = y) ▸ hz)).elim
  filter_upwards [h] with y hy
  let c : C := ⟨connectedComponentIn S y, y.val, y.property, rfl⟩
  rw [← hy c (mem_connectedComponentIn y.property)]
  exact mem_connectedComponentIn y.property

end DulacOmin
