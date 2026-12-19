module

public import PeriodTemplates.Theorem

@[expose] public section

/-!
# The input-size and degree bounds for semialgebraic parameter integrals
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Templates

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpPeriods.Boxes SharpPeriods.Volumes Set SharpLN.Delineation

variable {b a m N : ℕ}

def family (U : Set (RealSpace (b+a))) (S : Finset (RPoly (b+a))) (hU : Invariant S U)
    (A : RealSpace a → Set (RealSpace m)) (w : RealSpace a → RealSpace m → ℝ)
    (hn : b+a+2 ≤ N) (hm : m ≤ N) (h : TemplateBound (familyGraph A w) N) :
    Family b a m N 0 where
  dimension := hn
  fiber := A
  density := w
  template := of_tree (treeArity (by omega) hm) h
  domain := U
  tests := S
  cut := .of_signs hU (fun _ _ _ _ => rfl)

/-- There is no restriction on the coefficients, the length of the
Boolean combination for U, or the behavior on nonintegrable fibers. -/
def TreeEstimates (B : Assignment) (G K : ℕ → ℕ) : Prop :=
  ∀ (N b a m : ℕ) (U : Set (RealSpace (b+a))) (S : Finset (RPoly (b+a))),
    Invariant S U → b+a+2 ≤ N → m ≤ N →
    ∀ (A : RealSpace a → Set (RealSpace m)) (w : RealSpace a → RealSpace m → ℝ),
    TemplateBound (familyGraph A w) N →
      let V := U ∩ suffix ⁻¹' convergence A w
      let f : RealSpace (b+a) → RealSpace 1 := fun z _ => Volumes.value A w (suffix z)
      let X := branchGraph V (fun z v => v = f z)
      let D := testBudget S
      let J := (K N+3) * (D+K N+2)^(1000^(b+a+2))
      Psi (b+1) X (K N) J ∧ Psi b (initial '' V) (K N) J ∧
      B (b+1) X (K N) D ∧ B b (initial '' V) (K N) D ∧
      ∀ (p : RPoly (b+1)) (d : ℕ), p.totalDegree ≤ d →
        b₀ (polynomialZeros V f p) ≤ (↑((D+d+2)^G (K N)) : ℕ∞)

theorem Results.tree {B : Assignment} {G K : ℕ → ℕ} (h : Results B G K) : TreeEstimates B G K := by
  intro N b a m U S hU hb hm A w hw
  let Z := family U S hU A w hb hm hw
  obtain ⟨hg,hd⟩ := (h.2.1 _ _ _ _ _ Z).1
  exact ⟨hg,hd,h.2.2 _ _ _ _ Z⟩

def TreeClaims : Prop :=
  ∃ B G, Reduct.Sharp (Integrals periodFormat) B G ∧ Primrec (G ∘ periodFormat) ∧
    TreeEstimates B G periodFormat

theorem tree_verified : TreeClaims := by
  obtain ⟨_,B,G,hs,h⟩ := verified.1
  exact ⟨B,G,hs,h.1,h.tree⟩

end SharpPeriods.Templates
