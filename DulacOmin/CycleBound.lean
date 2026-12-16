module

public import DulacOmin.ReturnCycles
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

/-!
# Counting isolated whole orbits by definable representatives

This is the last argument of §7.2 of *A common o-minimal structure
for Dulac maps and first returns*. For a fixed field, a finite union
of opens from a countable basis can isolate at most one whole
periodic orbit. Every limit cycle can be isolated in this way.
Choose the lexicographically least point of each orbit. Each fibre
of this definable family of representatives is countable and thus
totally disconnected. The uniform bound for components bounds the
number of distinct whole orbits.

The definition of isolation and uniqueness of an orbit through a
point are from Alex Gerko's Dulac library. This deduction takes
the component bound and the two definable pair relations as inputs.
-/

noncomputable section
open Set TopologicalSpace Dulac Hilbert16.Interior.Bridge

namespace DulacOmin.Returns

/-- Countability needs only compactness and isolation, even without
uniqueness of solutions. -/
theorem countable_cycles (X : Plane → Plane) : (limitCycles X).Countable := by
  let B := countableBasis Plane
  let J := {s : Set (Set Plane) | s.Finite ∧ s ⊆ B}
  have hJ : J.Countable := countable_ofPred_finite_subset (countable_countableBasis Plane)
  let C := fun s : Set (Set Plane) => ⋃₀ {D | IsPeriodicOrbit X D ∧ D ⊆ ⋃ b ∈ s, b}
  apply (hJ.image C).mono
  rintro K ⟨hK, U, ho, hsub, hi⟩
  let W := {b ∈ B | b ⊆ U}
  have cover : K ⊆ ⋃ b ∈ W, b := by
    intro x hx
    obtain ⟨b, hb, hx', hU⟩ := (isBasis_countableBasis Plane).exists_subset_of_mem_open (hsub hx) ho
    exact mem_iUnion₂.mpr ⟨b, ⟨hb, hU⟩, hx'⟩
  obtain ⟨s, hs, hfin, hcov⟩ := hK.isCompact.elim_finite_subcover_image
    (fun b (hb : b ∈ W) => isOpen_of_mem_countableBasis hb.1) cover
  have hu : (⋃ b ∈ s, b) ⊆ U := iUnion₂_subset (fun b hb => (hs hb).2)
  refine ⟨s, ⟨hfin, fun b hb => (hs hb).1⟩, ?_⟩
  ext z
  constructor
  · rintro ⟨D, ⟨hD, hd⟩, hz⟩
    exact hi D hD (hd.trans hu) ▸ hz
  exact fun hz => ⟨K, ⟨hK, hcov⟩, hz⟩

private def before (x y : Plane) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

private theorem least_exists {C : Set Plane} (hc : IsCompact C) (hn : C.Nonempty) :
    ∃ x ∈ C, ∀ y ∈ C, ¬ before y x := by
  obtain ⟨z, hz, hm⟩ := hc.exists_isMinOn hn continuous_fst.continuousOn
  let D := C ∩ {p : Plane | p.1 = z.1}
  have hD : IsCompact D := hc.inter_right (isClosed_eq continuous_fst continuous_const)
  obtain ⟨x, hx, hmin⟩ := hD.exists_isMinOn ⟨z, hz, rfl⟩ continuous_snd.continuousOn
  refine ⟨x, hx.1, ?_⟩
  rintro y hy (h | ⟨he, h⟩)
  · exact (h.trans_eq hx.2).not_ge (hm hy)
  exact h.not_ge (hmin ⟨hy, he.trans hx.2⟩)

private theorem eq_least {x y : Plane} (h : ¬ before x y) (h' : ¬ before y x) : x = y := by
  have he : x.1 = y.1 := le_antisymm (le_of_not_gt (fun h₁ => h' (.inl h₁)))
    (le_of_not_gt (fun h₁ => h (.inl h₁)))
  exact Prod.ext he (le_antisymm (le_of_not_gt (fun h₁ => h' (.inr ⟨he.symm, h₁⟩)))
    (le_of_not_gt (fun h₁ => h (.inr ⟨he, h₁⟩))))

private def representatives (X : Plane → Plane) : Set Plane :=
  {x | SameCycle X x x ∧ ∀ y, SameOrbit X x y → ¬ before y x}

private theorem representatives_bijective {X : Plane → Plane} (hX : LocallyLipschitz X) :
    BijOn (fun x => {y | SameOrbit X x y}) (representatives X) (limitCycles X) := by
  let f := fun x => {y | SameOrbit X x y}
  have he {C : Set Plane} (hc : IsLimitCycle X C) {x : Plane} (hx : x ∈ C) : f x = C :=
    Set.ext fun _ => same_iff_mem hX hc.1 hx
  change BijOn f _ _
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨⟨C, hC, hx, _⟩, _⟩
    rw [he hC hx]
    exact hC
  · rintro x ⟨⟨C, hC, hx, _⟩, hm⟩ y ⟨⟨D, hD, hy, _⟩, hn⟩ h
    rw [he hC hx, he hD hy] at h
    subst D
    exact eq_least (hn x ⟨C, hC.1, hy, hx⟩) (hm y ⟨C, hC.1, hx, hy⟩)
  intro C hc
  obtain ⟨x, hx, hm⟩ := least_exists hc.1.isCompact hc.1.isConnected.nonempty
  exact ⟨x, ⟨⟨C, hc, hx, hx⟩, fun y hy => hm y ((same_iff_mem hX hc.1 hx).mp hy)⟩, he hc hx⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {T : Set Atom} {V : A × Plane → Plane}

private theorem representatives_definable (hp : Definable T (periodicPairs V))
    (hc : Definable T (cyclePairs V)) :
    Definable T {w : A × Plane | w.2 ∈ representatives (fun z => V (w.1, z))} := by
  let p := DefMap.var (T := T) (X := A × Plane)
  let q := DefMap.var (T := T) (X := (A × Plane) × Plane)
  have h₁ := (p.fst.pair (p.snd.pair p.snd)).test hc
  have h₂ := (q.fst.fst.pair (q.fst.snd.pair q.snd)).test hp
  have he : Definable T {w : (A × Plane) × Plane | w.2.1 = w.1.2.1} := by
    have h := (q.snd.fst.sub q.fst.snd.fst).test Definable.origin
    simpa only [id_eq, mem_singleton_iff, sub_eq_zero] using h
  have h₃ := (q.snd.fst.less q.fst.snd.fst).union (he.inter (q.snd.snd.less q.fst.snd.snd))
  exact h₁.inter (h₂.imp h₃.compl).every

/-- A bound on the number of distinct isolated images, uniform in
the parameters of a family of locally Lipschitz fields. -/
theorem cycle_bound (hb : PlanarBound T) (hv : ∀ a, LocallyLipschitz (fun z => V (a, z)))
    (hp : Definable T (periodicPairs V)) (hc : Definable T (cyclePairs V)) :
    ∃ n : ℕ, ∀ a, (limitCycles (fun z => V (a, z))).encard ≤ n := by
  obtain ⟨n, hn⟩ := hb (representatives_definable hp hc)
  refine ⟨n, fun a => ?_⟩
  let X := fun z => V (a, z)
  let S := representatives X
  have hh := representatives_bijective (hv a)
  have hS : S.Countable := hh.1.countable_of_injOn hh.2.1 (countable_cycles X)
  have hi : InjOn (connectedComponentIn S) S := by
    intro x hx y hy he
    exact hS.isTotallyDisconnected _ (connectedComponentIn_subset S x)
      isPreconnected_connectedComponentIn (mem_connectedComponentIn hx) (he.symm ▸ mem_connectedComponentIn hy)
  have he : (limitCycles X).encard = S.encard := by
    rw [← hh.image_eq]
    exact hh.2.1.encard_image
  rw [he, ← hi.encard_image]
  exact hn a

/-- Recover the degree-uniform bound from the two relations in the
full coefficient space. No limit-cycle bound is used as an input. -/
theorem degree_bound (hb : PlanarBound T) (d : ℕ)
    (hp : Definable T (periodicPairs (coefficientField d)))
    (hc : Definable T (cyclePairs (coefficientField d))) :
    ∃ n : ℕ, ∀ P Q : Poly, P.totalDegree ≤ d → Q.totalDegree ≤ d →
      (limitCycles (field P Q)).encard ≤ n := by
  have hv (a) : ContDiff ℝ 1 (fun z => coefficientField d (a, z)) :=
    contDiff_iff_contDiffAt.mpr fun z =>
      ((polynomial_coefficientField d).analytic a z (mem_univ _)).contDiffAt
  obtain ⟨n, hn⟩ := cycle_bound hb (fun a => (hv a).locallyLipschitz) hp hc
  refine ⟨n, fun P Q hP hQ => ?_⟩
  obtain ⟨a, he⟩ := Hilbert16.Connector.polynomial_system hP hQ
  rw [← he]
  exact hn a

end DulacOmin.Returns
