module

public import DulacOmin.FamiliesMonotone

@[expose] public section

/-!
# Assembling finite lists of tangency tests

Labels always vary in a finite-dimensional real space. Auxiliary
spaces may depend on the index of a rule and are never identified
across different tests.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge
namespace DulacOmin.Monotone.Tests

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {T : Set Atom} {V : A × Plane → Plane}

def singleton (T : Set Atom) (V : A × Plane → Plane) : Monotone.Tests T V where
  label := space Plane
  idx := Unit
  aux _ := space ℝ
  relation _ := {w | w.1.2 = w.1.1.2}
  definable _ := by
    let k := DefMap.var (T := T) (X := ((A × Plane) × Plane) × ℝ)
    have h := (k.fst.snd.sub k.fst.fst.snd).test .origin
    simpa only [mem_singleton_iff, id_eq, sub_eq_zero] using h
  tangent _ b _ u _ t _ _ _ h := by
    refine ⟨0, ?_⟩
    rw [zero_smul]
    exact (hasDerivAt_const t b).congr_of_eventuallyEq h

theorem singleton_points (a : A) (x : Plane) :
    (singleton T V).points a x = {x} := by
  ext y
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  exact fun h => ⟨(), (0 : ℝ), h⟩

variable (D E : Monotone.Tests T V)

def union : Monotone.Tests T V where
  label := space (D.label.X × E.label.X)
  idx := D.idx ⊕ E.idx
  aux := Sum.elim D.aux E.aux
  relation i := match i with
    | .inl j => {w | (((w.1.1.1, w.1.1.2.1), w.1.2), w.2) ∈ D.relation j}
    | .inr j => {w | (((w.1.1.1, w.1.1.2.2), w.1.2), w.2) ∈ E.relation j}
  definable i := by
    cases i with
    | inl j =>
      let k := DefMap.var (T := T) (X := ((A × D.label.X × E.label.X) × Plane) × (D.aux j).X)
      exact (((k.fst.fst.fst.pair k.fst.fst.snd.fst).pair k.fst.snd).pair k.snd).test
        (D.definable j)
    | inr j =>
      let k := DefMap.var (T := T) (X := ((A × D.label.X × E.label.X) × Plane) × (E.aux j).X)
      exact (((k.fst.fst.fst.pair k.fst.fst.snd.snd).pair k.fst.snd).pair k.snd).test
        (E.definable j)
  tangent a b i := by
    cases i with
    | inl j => exact D.tangent a b.1 j
    | inr j => exact E.tangent a b.2 j

theorem union_points (a : A) (x : D.label.X) (y : E.label.X) :
    (D.union E).points a (x, y) = D.points a x ∪ E.points a y := by
  ext v
  constructor
  · rintro ⟨i, z, h⟩
    cases i with
    | inl j => exact .inl ⟨j, z, h⟩
    | inr j => exact .inr ⟨j, z, h⟩
  rintro (⟨j, z, h⟩ | ⟨j, z, h⟩)
  · exact ⟨.inl j, z, h⟩
  exact ⟨.inr j, z, h⟩

def copies (n : ℕ) : Monotone.Tests T V where
  label := space (Fin n → D.label.X)
  idx := Fin n × D.idx
  aux i := D.aux i.2
  relation i := {w | (((w.1.1.1, w.1.1.2 i.1), w.1.2), w.2) ∈ D.relation i.2}
  definable i := by
    let k := DefMap.var (T := T) (X := ((A × (Fin n → D.label.X)) × Plane) × (D.aux i.2).X)
    let l := k.fst.fst
    let p : (Fin n → D.label.X) →L[ℝ] D.label.X := ContinuousLinearMap.proj i.1
    exact (((l.fst.pair (l.snd.apply p)).pair k.fst.snd).pair k.snd).test (D.definable i.2)
  tangent a b i := D.tangent a (b i.1) i.2

theorem copies_points {n : ℕ} (a : A) (b : Fin n → D.label.X) :
    (D.copies n).points a b = ⋃ i, D.points a (b i) := by
  ext v
  constructor
  · rintro ⟨⟨i, j⟩, z, h⟩
    exact mem_iUnion_of_mem i ⟨j, z, h⟩
  intro h
  obtain ⟨i, j, z, hz⟩ := mem_iUnion.mp h
  exact ⟨(i, j), z, hz⟩

end DulacOmin.Monotone.Tests
