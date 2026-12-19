module

public import FamilyPlanar
public import FamilyPieces
public import StrataProof
public import Outgoing
public import Speissegger.FamilyAnswer.Language

/-! # The uniform stratification for globally subanalytic families -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.Strata.Family
open Question Orders
open FamilyQuestion (fibre Given restrictedField)
open DulacOmin (Interprets sourceAtoms source_tests)

instance : Orders.Field restrictedField :=
  field_of_symbols FamilyQuestion.Operation.add FamilyQuestion.Operation.multiply
    FamilyQuestion.Relation.less (fun _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl)

theorem interpreted : Interprets sourceAtoms restrictedField := by
  constructor
  · intro n f
    have h := Subanalytic.interpreted.functions (FamilyQuestion.inputOperation f)
    cases f <;> exact h
  intro n r
  have h := Subanalytic.interpreted.relations (FamilyQuestion.inputRelation r)
  cases r
  exact h

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ]

theorem bounded (hL : Interprets sourceAtoms L) : BoundedFibres L := by
  intro A _ _ _ S hs hf
  obtain ⟨n,hn⟩ := Speissegger.COne.finite_bound source_tests (hs.source hL) hf
  refine ⟨n,fun a => ?_⟩
  exact_mod_cast (ncard_le_encard (fibre S a)).trans (hn a)

variable [Orders.Field L]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem uniform (hL : Interprets sourceAtoms L) {V : A × Plane → Plane} (hv : Orders.Map L V) :
    ∃ (m : ℕ) (W : Fin m → Set (A × Plane)) (g : A → Set Plane → Bool),
      Uniform L V W g :=
  decompose hv (tame hL) (bounded hL) (fun _ => velocity_map _)

theorem planar : PlanarClaims := by
  intro A _ _ _ V h
  exact uniform interpreted (Orders.of_given h)


/-- The input graph is restricted to the sphere. Nothing about the
values of the family away from the phase surface is used. -/
theorem chart_named {X : A × Space → Space} (hx : Defined L (graph (univ ×ˢ sphere) X)) :
    Orders.Map L (fun p : A × Plane => planeField (fun z => X (p.1,z)) p.2) := by
  have h : Orders.Map L (fun p : A × Plane => X (p.1,liftPoint p.2)) := by
    let q := Orders.Map.var (L := L) (X := (A × Plane) × Space)
    have h := ((q.fst.fst.pair (q.fst.snd.map lift_named)).pair q.snd).test hx
    apply Orders.Map.of_relation
    convert h using 1
    ext ⟨⟨a,z⟩,w⟩
    change X (a,liftPoint z) = w ↔
      (a ∈ univ ∧ liftPoint z ∈ sphere) ∧ X (a,liftPoint z) = w
    exact ⟨fun e => ⟨⟨mem_univ _,Sphere.embed_mem _⟩,e⟩,And.right⟩
  simp only [Example.ordinary_velocity]
  let z := (Orders.Map.var (L := L) (X := A × Plane)).snd
  let s := ((Orders.Map.const 1).add (z.fst.mul z.fst)).add (z.snd.mul z.snd)
  let t := s.div (Orders.Map.const 2)
  exact (t.mul (h.fst.fst.add (z.fst.mul h.snd))).pair
    (t.mul (h.fst.snd.add (z.snd.mul h.snd)))

theorem spherical : SphereClaims := by
  intro A _ _ _ X hx
  obtain ⟨m,W,g,h⟩ := uniform interpreted (chart_named (Orders.of_given hx))
  refine ⟨m,W,g,h,fun a => ?_⟩
  have hp := h.2 a
  refine ⟨sphere_partition hp.1,sphere_incident hp.2.1,fun hX => ?_⟩
  have ha := hp.adapted hX
  have hc := hp.coverage hX
  refine ⟨ha,hp.cover hX,outgoing _ hX _ _ hp,hc,?_⟩
  exact LeafGate.verified _ _ _ hX (ha.sections _) (fun H hH => Or.inl (ha.signs H hH)) hc

end Speissegger.Strata.Family
