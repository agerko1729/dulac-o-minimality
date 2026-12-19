module

public import SharpLN.PatchSeparation
public import SharpLN.SmoothClosedBands
public import SharpLN.SmoothDirectionChoices

/-!
# The conditions for constructing a flag

Layer n chooses ray n using the signs introduced at age n+1.
All n+1 active cuts must be older. The choice is independent
of their order and works for every admissible previous ray tuple.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.SmoothSA.Flags

open Set Function FiberDescent Ordinary FlagDirections

noncomputable section

variable {m q k D : ℕ} {p : Piece m k} {b η : ℝ}
    (c : Presentation q b η D p) (P : Patch m D) (C : ℕ → Finset (E k))
    {ι : Type} (f : ι → Pol m)

def separated (n : ℕ) (A : Finset ι) (x : Space m) (v : E k) : Prop :=
  ∀ (u : Fin n → E k), (∀ i, u i ∈ C i.val) → ∀ t ∈ P.plane x,
    (∀ i ∈ A, gradient (f i) x t = 0) →
    FlagRecursion.angle k n b * ‖coframe c x t‖ ≤ ‖project u (c.L (coframe c x t))‖ →
    gap k n < ‖project u v - project u (c.L (coframe c x t))‖

def Layers [DecidableEq ι] (age : ι → ℕ) (K : Set (Space m)) (j : ℕ) : Prop :=
  ∀ n < j, ∀ A : Finset ι, A.card = n+1 → (∀ i ∈ A, age i ≤ n) →
    ∀ N : Finset ι, ∃ v ∈ C n, ∀ x ∈ K, (∀ i ∈ A, MvPolynomial.eval x (f i) = 0) →
      (∀ i, age i = n+1 → if i ∈ N then MvPolynomial.eval x (f i) ≤ 0
        else 0 ≤ MvPolynomial.eval x (f i)) →
      separated c P C f n A x v

def AddLayer (K : Set (Space m)) (n M : ℕ) : Prop :=
  ∃ s ≤ M, ∃ g : Fin s → Pol m, (∀ i, (g i).totalDegree ≤ M) ∧
    P.Crossing (Sum.elim f g) ∧
    ∀ A : Finset ι, A.card = n+1 → ∀ N : Finset (Fin s), ∃ v ∈ C n,
      ∀ x ∈ K, (∀ i ∈ A, MvPolynomial.eval x (f i) = 0) → closedProfile g N x →
        separated c P C f n A x v

def Build (a : ℕ → ℕ → ℕ) : Prop :=
  ∀ {m q k D : ℕ} {p : Piece m k} {b η : ℝ}
    (c : Presentation q b η D p) (P : Patch m D) (C : ℕ → Finset (E k)),
    0 < b → k ≤ q → P.r+k=m → P.sourceE ⊆ p.source → Avoids C →
    (∀ j, (C j).card ≤ capacity k (width k j)) →
    ∀ {K : Set (Space m)}, IsCompact K → K ⊆ P.source →
    ∀ (n : ℕ), n < k → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → Pol m) (d : ℕ),
      D ≤ d → Fintype.card ι ≤ d → (∀ i, (f i).totalDegree ≤ d) → P.Crossing f →
      AddLayer c P C f K n ((d+2)^a m q)

end
end SharpLN.SmoothSA.Flags
