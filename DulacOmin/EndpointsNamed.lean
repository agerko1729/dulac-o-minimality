module

public import DulacOmin.EndpointsLanguage
public import DulacOmin.Common

@[expose] public section

/-! # A single first-order language for the two main theorems -/

noncomputable section
open Set Dulac Hilbert16.Interior.Bridge
namespace DulacOmin.Named

variable {T : Set Atom} {L : FirstOrder.Language} [L.Structure ℝ]

theorem Names.formula {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X}
    (h : Names L S) {n : ℕ} (e : (Fin n → ℝ) →L[ℝ] X) : (∅ : Set ℝ).Definable L (e ⁻¹' S) := by
  obtain ⟨r,hr⟩ := h n e
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨r.formula (fun i => .var (.inr i)),Set.ext fun x => ?_⟩
  exact (hr x).symm

/-- In the full language, first-order definability and geometric
definability coincide in every finite arity. -/
theorem definability {D : Set (ℝ → ℝ)} {r : D → ℝ}
    (h : Interprets T (language D r true (allRelations T)))
    (A : Set ℝ) (n : ℕ) (S : Set (Fin n → ℝ)) :
    A.Definable (language D r true (allRelations T)) S ↔ Definable T S := by
  constructor
  · exact h.definable
  intro hS
  let R : (language D r true (allRelations T)).Relations n := Relations.extra S hS
  apply Set.definable_iff_exists_formula_sum.mpr
  exact ⟨R.formula (fun i => .var (.inr i)),rfl⟩

def NamesFamilies (T : Set Atom) (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ (n : ℕ) (P Q : JointPoly n) (a : Fin n → ℝ) (o : Plane),
    SaddleOrNode (fun z => jointField P Q (a,z)) o →
    ∃ (Λ : Set (Fin n → ℝ)) (U : Set Plane), a ∈ Λ ∧ IsOpen Λ ∧ o ∈ U ∧ IsOpen U ∧
      Definable T (Λ ×ˢ U) ∧
      Names L (Cone.reach (jointField P Q) (Λ ×ˢ U)) ∧
      ∀ (H : Set ((Fin n → ℝ) × Plane)), Definable T H → H ⊆ Λ ×ˢ U →
        ∀ (I J : Set ((Fin n → ℝ) × ℝ)) (i j : (Fin n → ℝ) × ℝ → Plane),
          DefMap T I i → DefMap T J j → Names L (Cone.sectionHits (jointField P Q) H I J i j)

def NamesReturns (T : Set Atom) (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ (d : ℕ), Names L (Returns.periodicPairs (coefficientField d)) ∧
    Names L (Returns.cyclePairs (coefficientField d)) ∧
    ∀ W H : Set (Hilbert16.Connector.Data d × Plane), Definable T W → Definable T H →
      (∀ a, IsPreconnected (sliceAt W a)) → (∀ a, Disjoint (sliceAt H a) (sliceAt W a)) →
      Names L (Returns.returns (coefficientField d) W H) ∧
      Names L (Returns.markedReturns (coefficientField d) W H)

theorem families (h : Common T) {D : Set (ℝ → ℝ)} {d : D → ℝ} :
    NamesFamilies T (language D d true (allRelations T)) := by
  intro n P Q a o hs
  obtain ⟨Λ,U,h₁,h₂,h₃,h₄,hu,hr,hH⟩ := h.families _ P Q a o hs
  refine ⟨Λ,U,h₁,h₂,h₃,h₄,hu,names hr,fun H hd hu I J i j hi hj => ?_⟩
  exact names ((hH H hd hu).2.2 I J i j hi hj)

theorem returns (h : Common T) {D : Set (ℝ → ℝ)} {d : D → ℝ} :
    NamesReturns T (language D d true (allRelations T)) := by
  intro n
  have hp := polynomial_coefficientField n
  have hv := coefficientField_definable (T := T) n
  obtain ⟨hper,hcyc⟩ := h.periodic hp hv
  refine ⟨names hper,names hcyc,fun W H hw hh hc hd => ?_⟩
  obtain ⟨h₁,h₂⟩ := h.firstReturns hp hv hw hh hc hd
  exact ⟨names h₁,names h₂⟩

def Simultaneous (T : Set Atom) (D : Set (ℝ → ℝ)) : Prop :=
  ∃ d : D → ℝ, (∀ f, 0 < d f) ∧ Minimal (language D d false (fun _ => ∅)) ∧
    let L := language D d true (allRelations T)
    Minimal L ∧ NamesFamilies T L ∧ NamesReturns T L ∧ Interprets T L

theorem simultaneous (h : Common T) {D : Set (ℝ → ℝ)}
    (hd : ∀ f ∈ D, ∃ δ > 0, DefMap T (Ioo 0 δ) f) : Simultaneous T D := by
  choose d hpos hdef using fun f : D => hd f.val f.property
  have h₀ : Interprets T (language D d false (fun _ => ∅)) :=
    interprets (fun f => ⟨hpos f,hdef f⟩) (fun _ => empty_subset _)
  have hL : Interprets T (language D d true (allRelations T)) :=
    interprets (fun f => ⟨hpos f,hdef f⟩) (fun _ => Subset.rfl)
  exact ⟨d,hpos,fun _ _ hs => h₀.unary h.minimal hs,fun _ _ hs => hL.unary h.minimal hs,
    families h,returns h,hL⟩

theorem both (h : Common T) : Simultaneous T elementaryGerms :=
  simultaneous h (elementary_graphs h.individual)

end DulacOmin.Named
