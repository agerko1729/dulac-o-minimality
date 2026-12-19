module

public import PeriodDomains.Linear

@[expose] public section

/-!
# Path-independent scalar continuation from an initial class

A transported class need not return to its initial value around
a loop. Scalar path independence suffices when the transport has
constant coordinates in the slot trivializations.
-/

set_option autoImplicit false

noncomputable section

open Set SharpLN SharpLN.LN SharpLN.Delineation
open SharpLN.SmoothSA (Pol)

namespace SharpPeriods.Boxes

variable {a b m A N D : ℕ} {ι : Type*} {C : RealSpace a → Type*}

/-- Paths are confined to one branch piece, but may cross
many boundaries of the slot trivializations. -/
def Admissible (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι)
    {x y : RealSpace (b+a)} (γ : Path x y) : Prop :=
  ∀ t, γ t ∈ U ∧ l (γ t) = l x

theorem Admissible.trans {U : Set (RealSpace (b+a))} {l : RealSpace (b+a) → ι}
    {x y z : RealSpace (b+a)} {γ : Path x y} {δ : Path y z}
    (hγ : Admissible U l γ) (hδ : Admissible U l δ) : Admissible U l (γ.trans δ) := by
  have he : l y = l x := by simpa using (hγ 1).2
  intro t
  rw [Path.trans_apply]
  split
  · exact hγ _
  · exact ⟨(hδ _).1, (hδ _).2.trans he⟩

/-- Only the values of this operation on admissible paths matter. -/
abbrev Transport (b : ℕ) {a : ℕ} (C : RealSpace a → Type*) :=
  ∀ {x y : RealSpace (b+a)}, Path x y → C (suffix x) → C (suffix y)

def Composes (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι) (τ : Transport b C) : Prop :=
  ∀ {x y z} (γ : Path x y) (δ : Path y z), Admissible U l γ → Admissible U l δ →
    ∀ w, τ (γ.trans δ) w = τ δ (τ γ w)

/-- Each point is reachable from an initial class whose transported
pairing is independent of the chosen path. -/
def InitialScalar (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι) (τ : Transport b C)
    (pairing : ∀ c, C c → RealSpace m) (P : RealSpace (b+a) → RealSpace m) : Prop :=
  ∀ y ∈ U, ∃ x, ∃ w : C (suffix x), ∃ γ : Path x y, Admissible U l γ ∧
    ∀ z (δ : Path x z), Admissible U l δ → P z = pairing (suffix z) (τ δ w)

theorem InitialScalar.restart {U : Set (RealSpace (b+a))} {l : RealSpace (b+a) → ι}
    {τ : Transport b C} {pairing : ∀ c, C c → RealSpace m} {P : RealSpace (b+a) → RealSpace m}
    (h : InitialScalar U l τ pairing P) (hτ : Composes U l τ) (y) (hy : y ∈ U) :
    ∃ w : C (suffix y), ∀ z (δ : Path y z), Admissible U l δ → P z = pairing (suffix z) (τ δ w) := by
  obtain ⟨x, w, γ, hγ, he⟩ := h y hy
  refine ⟨τ γ w, fun z δ hδ => ?_⟩
  exact (he z (γ.trans δ) (hγ.trans hδ)).trans (congrArg (pairing (suffix z)) (hτ γ δ hγ hδ w))

/-- A local table of basis evaluations and coordinates. The
coefficients may be arbitrarily large. The costs, pairing identity
and compatibility with transport are separate hypotheses. -/
def BasisTables (A : ℕ) (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι)
    (p : Finset (Pol a)) (τ : Transport b C) (pairing : ∀ c, C c → RealSpace m) : Prop :=
  ∀ y ∈ U, ∃ k q F d : ℕ, ∃ g : Fin k → RealSpace a → RealSpace q,
    ∃ coord : ∀ c, C c → Fin k → Fin m → Fin q → ℝ,
      F + (m+a+k*q) ≤ A-b ∧ k*(d+2)+2 ≤ A ∧
      (∀ i, GraphOn (suffix '' branchPiece U l p y) (g i) F d) ∧
      (∀ c ∈ suffix '' branchPiece U l p y, ∀ w, pairing c w = weighted (coord c w) (fun i => g i c)) ∧
      (∀ z (γ : Path y z), (∀ t, γ t ∈ branchPiece U l p y) →
        ∀ w, coord (suffix z) (τ γ w) = coord (suffix y) w)

theorem InitialScalar.pathwise {U : Set (RealSpace (b+a))} {l : RealSpace (b+a) → ι}
    {p : Finset (Pol a)} {τ : Transport b C} {pairing : ∀ c, C c → RealSpace m}
    {P : RealSpace (b+a) → RealSpace m} (h : InitialScalar U l τ pairing P)
    (hτ : Composes U l τ) (ht : BasisTables A U l p τ pairing) :
    Pathwise A U l p (fun z v => v = P z) := by
  intro y hy
  obtain ⟨w, hw⟩ := h.restart hτ y hy
  obtain ⟨k, q, F, d, g, coord, hf, hd, hg, hpair, hfix⟩ := ht y hy
  have hc := weighted_cost (coord (suffix y) w) g hg
  simp only [Fintype.card_fin] at hc
  obtain ⟨E, hE, he⟩ := hc.enlarge hf hd
  refine ⟨E, hE, fun z hj v => ?_⟩
  have hm := mem_image_of_mem suffix hj.target_mem
  obtain ⟨γ, hγ⟩ := hj
  have hadm : Admissible U l γ := fun t => ⟨(hγ t).1, (hγ t).2.1⟩
  have hcoord : coord (suffix z) (τ γ w) = coord (suffix y) w := hfix z γ hγ w
  change v = P z ↔ _
  rw [he _ hm, hw z γ hadm, hpair _ hm, hcoord]

/-- Reduction to the basis evaluation bounds, uniformly in
the initial class and in the monodromy of the class. -/
theorem transported_cost {s : Finset (Pol N)} {p : Finset (Pol a)} {U : Set (RealSpace (b+a))}
    {l : RealSpace (b+a) → ι} {τ : Transport b C} {pairing : ∀ c, C c → RealSpace m}
    {P : RealSpace (b+a) → RealSpace m} (hk : b+a ≤ N) (hs : ListBound s D)
    (hp : ListBound p A) (hm : m ≤ 2) (hA : b+a+3 ≤ A) (hU : CutDomain s U l)
    (h : InitialScalar U l τ pairing P) (hτ : Composes U l τ) (ht : BasisTables A U l p τ pairing) :
    Psi (b+m) (branchGraph U (fun z v => v = P z)) A
      ((A+3) * (D+A+2)^cadExponent N) :=
  branch_cost hk hs hp hm hA hU (h.pathwise hτ ht)

end SharpPeriods.Boxes
