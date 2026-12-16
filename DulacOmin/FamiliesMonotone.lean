module

public import DulacOmin.FamiliesTest
public import DulacOmin.FamiliesTangency

@[expose] public section

/-!
# Recovering a monotone passage from finitely many local tests

The proof uses the component argument of §5. The labels, including the anchors and auxiliary parameters, are
held fixed in a component test. Only afterwards are the labels quantified.
The auxiliary geometric results needed here are stated as hypotheses
in terms of the underlying families of sets.
-/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface Hilbert16 Hilbert16.Assembly
open Hilbert16.Interior Hilbert16.Interior.Bridge
namespace DulacOmin.Monotone

/-- Definability of component membership with the parameters held fixed. -/
def FamilyComponents (T : Set Atom) : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set (X × Plane)}, Definable T S →
    Definable T {w : X × Ends | w.2.2 ∈ connectedComponentIn {x | (w.1, x) ∈ S} w.2.1}

theorem runs_mono {V : Plane → Plane} {U W : Set Plane} {x y : Plane}
    (hs : U ⊆ W) (h : Runs V U x y) : Runs V W x y := by
  obtain ⟨t, u, ht, hx, hy, hu⟩ := h
  exact ⟨t, u, ht, hx, hy, fun s h => ⟨(hu s h).1, hs (hu s h).2⟩⟩

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {T : Set Atom} {V : A × Plane → Plane} {K : Set (A × Plane)}

def region (V : A × Plane → Plane) (l : Plane →L[ℝ] ℝ) (K : Set (A × Plane)) (a : A) :
    Set Plane := {x | (a, x) ∈ K ∧ l (V (a, x)) ≠ 0}

/-- A finite list of tests. Projected points can have multiple witnesses.
Every differentiable local lift has velocity parallel to the field. -/
structure Tests (T : Set Atom) (V : A × Plane → Plane) where
  label : FiniteSpace
  idx : Type
  [finite : Finite idx]
  aux : idx → FiniteSpace
  relation : ∀ i, Set (((A × label.X) × Plane) × (aux i).X)
  definable : ∀ i, Definable T (relation i)
  tangent : ∀ (a : A) (b : label.X) i (u : ℝ → Plane) (z : ℝ → (aux i).X) (t : ℝ),
    V (a, u t) ≠ 0 → DifferentiableAt ℝ u t → DifferentiableAt ℝ z t →
    (∀ᶠ s in 𝓝 t, (((a, b), u s), z s) ∈ relation i) →
    ∃ r : ℝ, HasDerivAt u (r • V (a, u t)) t

attribute [instance] Tests.finite

def Tests.points (D : Tests T V) (a : A) (b : D.label.X) : Set Plane :=
  {v | ∃ i z, (((a, b), v), z) ∈ D.relation i}

/-- The labels can be chosen separately for each segment. No regular
dependence of those choices on the other parameters is required. -/
def Tests.Covers (D : Tests T V) (l : Plane →L[ℝ] ℝ) (K : Set (A × Plane)) : Prop :=
  ∀ (a : A) (u : ℝ → Plane) (t : ℝ), 0 < t →
    (∀ s ∈ Icc 0 t, HasDerivAt u (V (a, u s)) s ∧ u s ∈ region V l K a) →
    ∃ b, ∀ s ∈ Icc 0 t, u s ∈ D.points a b

variable (D : Tests T V) (l : Plane →L[ℝ] ℝ) (K : Set (A × Plane))

def Tests.candidate : Set ((A × D.label.X) × Plane) :=
  {w | w.2 ∈ region V l K w.1.1 ∧ w.2 ∈ D.points w.1.1 w.1.2}

theorem Tests.candidate_definable (hv : DefMap T univ V) (hk : Definable T K) :
    Definable T (D.candidate l K) := by
  let d := DefMap.var (T := T) (X := (A × D.label.X) × Plane)
  let q := d.fst.fst.pair d.snd
  have hreg := (q.test hk).inter (((q.map hv).apply l).test .origin).compl
  have hp (i) : Definable T {w | ∃ z, (w, z) ∈ D.relation i} :=
    (D.definable i).ex
  have he : D.candidate l K =
      {w | w.2 ∈ region V l K w.1.1} ∩ ⋃ i, {w | ∃ z, (w, z) ∈ D.relation i} := by
    ext w
    simp only [candidate, points, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
  rw [he]
  exact hreg.inter (.finite_iUnion hp)

theorem Tests.component_sameLeaf (hdc : DifferentiableChoice T) (hc : ComponentTheorem T)
    (hs : Definable T (D.candidate l K)) (a : A)
    (ha : AnalyticOnNhd ℝ (fun y => V (a, y)) univ) (b : D.label.X) (x y : Plane)
    (hxy : y ∈ connectedComponentIn {v | ((a, b), v) ∈ D.candidate l K} x) :
    Tangency.SameLeaf (fun v => V (a, v)) (region V l K a) x y := by
  let R (i) := {w : Plane × (D.aux i).X |
    ((a, b), w.1) ∈ D.candidate l K ∧ (((a, b), w.1), w.2) ∈ D.relation i}
  have hd (i) : Definable T (R i) := by
    let k := DefMap.var (T := T) (X := Plane × (D.aux i).X)
    let q := (DefMap.const (a, b)).pair k.fst
    exact (q.test hs).inter ((q.pair k.snd).test (D.definable i))
  let S := {v | ((a, b), v) ∈ D.candidate l K}
  have hS : Definable T S := ((DefMap.const (a, b)).pair DefMap.var).test hs
  have he (v) (hv : v ∈ S) : ∃ i z, (v, z) ∈ R i := by
    obtain ⟨i, z, hz⟩ := hv.2
    exact ⟨i, z, hv, hz⟩
  have hn (v) (hv : v ∈ S) : V (a, v) ≠ 0 :=
    fun hz => hv.1.2 (by rw [hz, map_zero])
  have ht (i) : CurvesTangent (fun v => V (a, v)) (R i) := by
    intro u z t hu hz hh
    exact D.tangent a b i u z t (hn _ hh.self_of_nhds.1) hu hz (hh.mono fun _ hv => hv.2)
  have h := sameLeaf_component D.aux R hdc hc ha hn hS hd he ht hxy
  have hsub : S ⊆ region V l K a := fun _ h => h.1
  exact h.imp id (fun h' => h'.imp (runs_mono hsub) (runs_mono hsub))

theorem Tests.runs_iff_component (hdc : DifferentiableChoice T) (hc' : ComponentTheorem T)
    (hs : Definable T (D.candidate l K)) (hcover : D.Covers l K) (a : A)
    (ha : AnalyticOnNhd ℝ (fun y => V (a, y)) univ) (x y : Plane) :
    Runs (fun v => V (a, v)) (region V l K a) x y ↔
      0 < l (V (a, x)) * (l y - l x) ∧
      ∃ b, y ∈ connectedComponentIn {v | ((a, b), v) ∈ D.candidate l K} x := by
  have hc : Continuous (fun v => V (a, v)) :=
    continuous_iff_continuousAt.mpr fun v => (ha v (mem_univ _)).continuousAt
  have hn : ∀ v ∈ region V l K a, l (V (a, v)) ≠ 0 := fun _ h => h.2
  constructor
  · intro h
    refine ⟨(Tangency.forward_sign h hc l hn).1, ?_⟩
    obtain ⟨t, u, ht, hx, hy, hu⟩ := h
    obtain ⟨b, hb⟩ := hcover a u t ht hu
    have hd : ContinuousOn u (Icc 0 t) := fun s h => (hu s h).1.continuousAt.continuousWithinAt
    have h₁ : x ∈ u '' Icc 0 t := ⟨0, left_mem_Icc.mpr ht.le, hx⟩
    have h₂ : y ∈ u '' Icc 0 t := ⟨t, right_mem_Icc.mpr ht.le, hy⟩
    refine ⟨b, (isPreconnected_Icc.image u hd).subset_connectedComponentIn h₁ ?_ h₂⟩
    rintro _ ⟨s, h, rfl⟩
    exact ⟨(hu _ h).2, hb _ h⟩
  rintro ⟨hp, b, hxy⟩
  exact (Tangency.runs_iff hc l hn).mpr ⟨D.component_sameLeaf l K hdc hc' hs a ha b x y hxy, hp⟩

theorem runs_definable (hv : DefMap T univ V)
    (ha : ∀ a, AnalyticOnNhd ℝ (fun y => V (a, y)) univ) (hk : Definable T K)
    (hf : FamilyComponents T) (hdc : DifferentiableChoice T) (hc : ComponentTheorem T)
    (hcover : D.Covers l K) :
    Definable T {w : A × Ends |
      Runs (fun y => V (w.1, y)) (region V l K w.1) w.2.1 w.2.2} := by
  let k := DefMap.var (T := T) (X := A × Ends)
  have hsign := ((((k.fst.pair k.snd.fst).map hv).apply l).smul
    ((k.snd.snd.apply l).sub (k.snd.fst.apply l))).test .positive
  have hs := D.candidate_definable l K hv hk
  let j := DefMap.var (T := T) (X := (A × Ends) × D.label.X)
  have hh := (((j.fst.fst.pair j.snd).pair j.fst.snd).test (hf hs)).ex
  have he : {w : A × Ends | Runs (fun y => V (w.1, y)) (region V l K w.1) w.2.1 w.2.2} =
      {w | 0 < l (V (w.1, w.2.1)) * (l w.2.2 - l w.2.1)} ∩
      {w | ∃ b, w.2.2 ∈ connectedComponentIn {v | ((w.1, b), v) ∈ D.candidate l K} w.2.1} := by
    ext w
    exact D.runs_iff_component l K hdc hc hs hcover _ (ha _) _ _
  rw [he]
  exact hsign.inter hh

end DulacOmin.Monotone
