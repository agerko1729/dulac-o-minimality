module

public import SharpPfaffian.Pfaffian.Witness

@[expose] public section

/-!
# The full generator language

Finiteness of the rule array is all that is needed to obtain
some costs for given definable partial graphs. There is no uniform
complexity restriction in the definition of the resulting structure.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Pfaffian

open SharpLN.Extension SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set


variable {p n F D : ℕ}

theorem lnDefinable_iff (X : Set (RealSpace p)) :
    LNDefinable X ↔ Expressible LNGraphs X :=
  SharpPeriods.Language.definable_iff X

private theorem common {ι : Type} [Fintype ι] {a : ι → ℕ} (X : (i : ι) → Set (RealSpace (a i)))
    (hx : ∀ i, LNDefinable (X i)) : ∃ K, ∀ i, Cost LNGraphs (a i) (X i) K K := by
  classical
  have h (i) := (lnDefinable_iff (X i)).mp (hx i)
  choose u v hv using h
  let K := Finset.univ.sup (fun i => u i + v i)
  refine ⟨K, fun i => ?_⟩
  have hi : u i + v i ≤ K := Finset.le_sup (f := fun i => u i + v i) (Finset.mem_univ i)
  exact (hv i).enlarge (by omega) (by omega)

namespace Witness

variable {g : Witness p n}

theorem supported_iff : g.supported ↔ ∃ F D, g.charged LNGraphs F D := by
  constructor
  · rintro ⟨hg, hb, hout⟩
    obtain ⟨k, d, hg⟩ := (lnDefinable_iff _).mp hg
    obtain ⟨u, v, ho⟩ := (lnDefinable_iff _).mp hout
    obtain ⟨r, hr⟩ := common (fun i : Fin n × Fin p =>
      sectionGraph (g.coefficientDomain i.1 i.2) (g.b i.1 i.2)) (fun i => hb _ _)
    let F := p+n+1+k+u+r
    let D := 1+d+v+r
    refine ⟨F, D, by unfold F; omega, ?_, ho.enlarge (by unfold F; omega) (by unfold D; omega)⟩
    refine ⟨by unfold F; omega, by unfold D; omega,
      hg.enlarge (by unfold F; omega) (by unfold D; omega), fun i j => ?_⟩
    exact (hr (i,j)).enlarge (by unfold F; omega) (by unfold D; omega)
  · rintro ⟨F, D, _, hg, ho⟩
    exact ⟨(lnDefinable_iff _).mpr ⟨_, _, hg.domain⟩,
      fun i j => (lnDefinable_iff _).mpr ⟨_, _, hg.rule i j⟩,
      (lnDefinable_iff _).mpr ⟨_, _, ho⟩⟩

theorem change_base {A B : Assignment} (h : ∀ m X F D, A m X F D → Cost B m X F D)
    (hc : g.charged A F D) : g.charged B F D :=
  ⟨hc.1, ⟨hc.2.1.arity, hc.2.1.positive, exact_cost h hc.2.1.domain,
    fun i j => exact_cost h (hc.2.1.rule i j)⟩, exact_cost h hc.2.2⟩

end Witness

/-- Named predicates ignoring costs. -/
inductive Generator : {n : ℕ} → Set (RealSpace n) → Prop where
  | ln {n F D : ℕ} {X : Set (RealSpace n)} : LNGraphs n X F D → Generator X
  | pf {p n : ℕ} (g : Witness p n) : g.supported → Generator g.graph

/-- Charge the analytically witnessed graph by its actual data. -/
inductive Atoms : Assignment where
  | ln {n F D : ℕ} {X : Set (RealSpace n)} : LNGraphs n X F D → Atoms n X F D
  | pf {p n F D : ℕ} (g : Witness p n) : g.charged LNGraphs F D → Atoms (p+1) g.graph F D

/-- Relation symbols of the expansion are exactly the LN graphs
and the analytic outputs with partial definable witnesses. -/
theorem generators_iff (X : Set (RealSpace n)) :
    (∃ F D, Atoms n X F D) ↔ Generator X := by
  constructor
  · rintro ⟨F, D, h⟩
    cases h with
    | ln hx => exact .ln hx
    | pf g hg => exact .pf g (Witness.supported_iff.mpr ⟨_, _, hg⟩)
  · intro h
    cases h with
    | ln hx => exact ⟨_, _, .ln hx⟩
    | pf g hg =>
      obtain ⟨F, D, h⟩ := Witness.supported_iff.mp hg
      exact ⟨F, D, .pf g h⟩

abbrev language := SharpPeriods.Language.language Atoms

def Definable (X : Set (RealSpace n)) : Prop := (univ : Set ℝ).Definable language X

theorem definable_iff (X : Set (RealSpace n)) : Definable X ↔ Expressible Atoms X :=
  SharpPeriods.Language.definable_iff X


end SharpLN.Pfaffian
