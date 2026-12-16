module

public import DulacOmin.CycleBound
public import DulacOmin.EndpointsNamed
public import DulacOmin.EndpointsTransition
public import DulacOmin.FamiliesContinuity
public import DulacOmin.ResolutionNormal
public import DulacOmin.ResolutionSector
public import DulacOmin.Source

@[expose] public section

/-!
# The two main theorems and extensions

The proof of `common_expansion` fixes the language before quantifying over
the fields. The statements below expose its conclusions separately.
-/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge

namespace DulacOmin

set_option autoImplicit false
local notation "Lx" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "Ly" => ContinuousLinearMap.snd ℝ ℝ ℝ

/-- No elimination, complement, component, selection or passage hypothesis. -/
theorem common_expansion : Common sourceAtoms :=
  common_of_tests source_tests source_supply

/-- The ordered field with restricted analytic functions and the graphs of
all the individual Dulac germs is o-minimal. One larger first-order language
also names the joint polynomial passages and global returns. -/
theorem named_maps : Named.Simultaneous sourceAtoms Named.elementaryGerms :=
  Named.both common_expansion

/-- Every pair of section germs at a saddle sector has a first-hit
representative which is itself a binary predicate of the language. -/
def NamesSectors (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ (X : Plane → Plane) (o : Plane), SaddleOrNode X o →
    ∀ (C : Transport.Model.Sector X o) (i j : ℝ → Plane), C.Gates i j →
      ∃ a > 0, ∃ b > 0, ∃ R : L.Relations 2,
        ∀ w : Fin 2 → ℝ, FirstOrder.Language.Structure.RelMap R w ↔
          (w 0,w 1) ∈ Transport.sectionGraph X C.region (Ioo 0 a) (Ioo 0 b) i j

/-- The two theorems in Mathlib's first-order semantics, with all
physical sections quantified *after* the common language is fixed. -/
theorem physical_maps :
    ∃ r : Named.elementaryGerms → ℝ, (∀ f, 0 < r f) ∧
      let L₀ := Named.language Named.elementaryGerms r false (fun _ => ∅)
      let L := Named.language Named.elementaryGerms r true (Named.allRelations sourceAtoms)
      Named.Minimal L₀ ∧ NamesSectors L₀ ∧ Named.Minimal L ∧ NamesSectors L ∧
      Named.NamesFamilies sourceAtoms L ∧ Named.NamesReturns sourceAtoms L ∧
      (∀ (A : Set ℝ) (n : ℕ) (S : Set (Fin n → ℝ)),
        A.Definable L S ↔ Definable sourceAtoms S) := by
  obtain ⟨r,hr,h₀,h,hf,hg,hi⟩ := named_maps
  have hs (e : Bool) (P : Named.Predicates) :
      NamesSectors (Named.language Named.elementaryGerms r e P) := by
    intro X o hX C i j hc
    exact hc.named hX Subset.rfl r hr e P
  exact ⟨r,hr,h₀,hs _ _,h,hs _ _,hf,hg,Named.definability hi⟩

theorem source_oMinimal : OMinimal sourceAtoms :=
  common_expansion.minimal

theorem firstOrder_oMinimal {L : FirstOrder.Language} [L.Structure ℝ]
    (h : Interprets sourceAtoms L) {A s : Set ℝ} (hs : A.Definable₁ L s) :
    Wilkie.UnaryPieceDecomposable s :=
  h.unary source_oMinimal hs

/-- Individual analytic fields, in the common expansion. -/
theorem individual :
    OMinimal sourceAtoms ∧ ExpandsRanExp sourceAtoms ∧
    ∀ (X : Plane → Plane) (o : Plane), SaddleOrNode X o → IndividualPassage sourceAtoms X o :=
  ⟨common_expansion.minimal,common_expansion.expands,common_expansion.individual⟩

/-- Build the transition from a topological sector and two physical sections. -/
theorem dulac_transition {X : Plane → Plane} {o : Plane} (h : SaddleOrNode X o)
    (C : Transport.Model.Sector X o) {i j : ℝ → Plane} (hg : C.Gates i j) :
    ∃ d e f, C.Realizes i j f d e ∧ Tendsto f (𝓝[>] 0) (𝓝[>] 0) ∧
      DefMap sourceAtoms (Ioo 0 d) f :=
  hg.definable h.1 (common_expansion.individual X o h)

theorem polycycle_germ {ε : ℝ} (he : 0 < ε) {f : ℝ → ℝ}
    (h : PassageWord sourceAtoms (graphOn (Ioo 0 ε) f)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ((∀ t ∈ Ioo 0 δ, f t = t) ∨ (∀ t ∈ Ioo 0 δ, f t ≠ t)) :=
  polycycle source_oMinimal he h

/-- Joint definability for polynomial families. -/
theorem families :
    OMinimal sourceAtoms ∧ ExpandsRanExp sourceAtoms ∧
    ∀ (n : ℕ) (P Q : JointPoly n) (a : Fin n → ℝ) (o : Plane),
      SaddleOrNode (fun y => jointField P Q (a,y)) o →
      Cone.LocalPassage sourceAtoms (jointField P Q) a o :=
  ⟨common_expansion.minimal,common_expansion.expands,common_expansion.families⟩

theorem simple_spectrum {n : ℕ} (P Q : JointPoly n) (a : Fin n → ℝ) (o : Plane)
    (h : Cone.SimpleReal (fderiv ℝ (fun y => jointField P Q (a,y)) o)) :
    Cone.LocalPassage sourceAtoms (jointField P Q) a o :=
  Cone.local_polynomial (squarePassage source_tests source_supply) P Q h

/-- Coefficients may vary by any definable map continuous at the reference point. -/
theorem local_coefficients {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] {d : ℕ} {c : A → Connector.Data d} {a : A} {o : Plane}
    (hc : DefMap sourceAtoms univ c) (ht : ContinuousAt c a)
    (hs : Cone.SimpleReal (fderiv ℝ (Connector.system (c a)) o)) :
    Cone.LocalPassage sourceAtoms (fun w => Connector.system (c w.1) w.2) a o :=
  Cone.local_coefficients (squarePassage source_tests source_supply) hc ht hs

/-- The coefficient space includes every planar field of total degree ≤ d. -/
theorem monotone_passages (d : ℕ) {H : Set (Connector.Data d × Plane)}
    (hH : Definable sourceAtoms H) :
    Definable sourceAtoms (Cone.mono (coefficientField d) H Lx) ∧
    Definable sourceAtoms (Cone.mono (coefficientField d) H Ly) :=
  common_expansion.monotone (polynomial_coefficientField d) (coefficientField_definable d) hH

theorem first_returns (d : ℕ) {W H : Set (Connector.Data d × Plane)}
    (hW : Definable sourceAtoms W) (hH : Definable sourceAtoms H)
    (hc : ∀ a, IsPreconnected (sliceAt W a)) (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (Returns.returns (coefficientField d) W H) ∧
    Definable sourceAtoms (Returns.markedReturns (coefficientField d) W H) :=
  common_expansion.firstReturns (polynomial_coefficientField d) (coefficientField_definable d)
    hW hH hc hd

theorem periodic_orbits (d : ℕ) :
    Definable sourceAtoms (Returns.periodicPairs (coefficientField d)) ∧
    Definable sourceAtoms (Returns.cyclePairs (coefficientField d)) :=
  common_expansion.periodic (polynomial_coefficientField d) (coefficientField_definable d)

/-- The argument at the end of §7 recovers a bound in terms of degree alone. -/
theorem limit_cycle_bound (d : ℕ) :
    ∃ n : ℕ, ∀ P Q : Poly, P.totalDegree ≤ d → Q.totalDegree ≤ d →
      (limitCycles (field P Q)).encard ≤ n := by
  have hb : Returns.PlanarBound sourceAtoms := by
    intro X _ _ _ S hS
    exact family_bound source_tests hS
  exact Returns.degree_bound hb d (periodic_orbits d).1 (periodic_orbits d).2

theorem index_domains (d : ℕ) {G H : Set (Connector.Data d × Plane)}
    (hg : Definable sourceAtoms G) (ho : ∀ a, IsOpen (Cone.fibre G a))
    (hs : ∀ a, (Cone.fibre G a).Nonempty → SimplyConnectedSpace (Cone.fibre G a))
    (hh : Definable sourceAtoms H) (hsub : H ⊆ G) :
    Definable sourceAtoms
      {a | Index.Nonpositive (fun z => coefficientField d (a,z)) (Cone.fibre G a)} ∧
      Definable sourceAtoms (Cone.reach (coefficientField d) (Index.region (coefficientField d) G H)) ∧
      ∀ S, Definable sourceAtoms S →
        Definable sourceAtoms (Cone.hits (coefficientField d) (Index.region (coefficientField d) G H) S) :=
  common_expansion.indexDomains (polynomial_coefficientField d) (coefficientField_definable d)
    hg ho hs hh hsub

/-- A polynomial topological saddle can be treated without resolution. -/
theorem polynomial_topological_saddle {U Z : Set Plane} {e : U ≃ₜ Z}
    {P Q : Poly} (he : Resolution.OrbitalChart (field P Q) U Z e) (hu : IsOpen U)
    (hz : IsOpen Z) {o : Plane} (ho : o ∈ U) :
    ∃ H, IsOpen H ∧ o ∈ H ∧ H ⊆ U ∧
      ∀ (s t : Resolution.Section (field P Q) U) (D : ℝ → ℝ),
        (∀ x ∈ s.interval, D x ∈ t.interval ∧
          Runs (field P Q) (Cone.regular (field P Q) H) (s.curve x) (t.curve (D x))) →
        DefMap sourceAtoms s.interval D := by
  have hb : Returns.PlanarBound sourceAtoms := by
    intro X _ _ _ S hS
    exact family_bound source_tests hS
  exact he.polynomial_passage (squarePassage source_tests source_supply) hb hu hz ho

/-- Construct the physical transition at a polynomial topological saddle. -/
theorem polynomial_saddle_transition {U Z : Set Plane} {e : U ≃ₜ Z}
    {P Q : Poly} (he : Resolution.OrbitalChart (field P Q) U Z e) (hu : IsOpen U)
    (hz : IsOpen Z) {o : Plane} (ho : o ∈ U) {C : Transport.Model.Sector (field P Q) o}
    {i j : ℝ → Plane} (hg : C.Gates i j) (ht : det (field P Q (i 0)) (deriv i 0) ≠ 0) :
    ∃ d b f, C.Realizes i j f d b ∧ Tendsto f (𝓝[>] 0) (𝓝[>] 0) ∧
      DefMap sourceAtoms (Ioo 0 d) f :=
  Resolution.LocalGraphs.sector (polynomial_topological_saddle he hu hz ho) hg ht

/-- Conditional on existence of the geometric resolution. Divisor invariance
and the types of the lifted singularities are derived from the orbital chart. -/
theorem analytic_topological_saddle_of_resolution
    {V : Plane → Plane} {M : Type} [TopologicalSpace M] {U Z : Set Plane}
    {proj : M → Plane} (h : Resolution.NormalResolution V U proj)
    {e : U ≃ₜ Z} (he : Resolution.OrbitalChart V U Z e) (hu : IsOpen U) (hz : IsOpen Z)
    (h₀ : 0 ∈ U) (hv : V 0 = 0) (ha : AnalyticOnNhd ℝ V U) :
    ∃ W, IsOpen W ∧ 0 ∈ W ∧ W ⊆ U ∧ ∀ (s t : Resolution.Section V U) (D : ℝ → ℝ),
      (∀ x ∈ s.interval, D x ∈ t.interval ∧
        Runs V (Cone.regular V W) (s.curve x) (t.curve (D x))) →
      DefMap sourceAtoms s.interval D :=
  (h.of_chart he hu hz ha).passage source_supply (component_theorem source_tests) he hu hz h₀ hv ha

theorem analytic_saddle_transition_of_resolution
    {V : Plane → Plane} {M : Type} [TopologicalSpace M] {U Z : Set Plane}
    {proj : M → Plane} (h : Resolution.NormalResolution V U proj)
    {e : U ≃ₜ Z} (he : Resolution.OrbitalChart V U Z e) (hu : IsOpen U) (hz : IsOpen Z)
    (h₀ : 0 ∈ U) (hv : V 0 = 0) (ha : AnalyticOnNhd ℝ V U)
    {C : Transport.Model.Sector V 0} {i j : ℝ → Plane}
    (hg : C.Gates i j) (ht : det (V (i 0)) (deriv i 0) ≠ 0) :
    ∃ d b f, C.Realizes i j f d b ∧ Tendsto f (𝓝[>] 0) (𝓝[>] 0) ∧
      DefMap sourceAtoms (Ioo 0 d) f :=
  Resolution.LocalGraphs.sector
    (analytic_topological_saddle_of_resolution h he hu hz h₀ hv ha) hg ht

end DulacOmin
