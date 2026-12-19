module

public import SharpLN.AnnularTheorem
public import SharpLN.GraphProducts
public import SharpLN.MorseCounts

/-!
# Real chart estimates from the ordinary complex estimate

The annular reduction and the perturbation of real gradients use
regular complex zeros. Each estimate here is independent of the
number of logarithmic strips and the reciprocal inner radii.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular

open AnnularRecursion Set Morse FiberDescent

noncomputable section

/-- The zero count in §3. No Euler coordinate is present. -/
def OrdinaryEstimate (E : ℕ → ℕ) : Prop :=
  ∀ n B d N, RegularCounts n 0 B d N → N ≤ ((d : ℝ) + 2)^E B

/-- One exponent for all numbers of Euler coordinates. -/
def ProductEstimate (E : ℕ → ℕ) : Prop :=
  ∀ n s B d N, RegularCounts n s B d N → N ≤ ((d : ℝ) + 2)^E B

theorem product_of_ordinary {E₀ : ℕ → ℕ} (hp : Primrec E₀) (h : OrdinaryEstimate E₀) :
    ∃ E, Primrec E ∧ ProductEstimate E := by
  obtain ⟨E, he, hb⟩ := uniform_bound_of_cuts hp
  refine ⟨E, he, fun n s B d N hN => ?_⟩
  cases hN with
  | @mk J inst dec P L k b t G T F hz =>
    exact hb RegularCounts (fun n B d N _ _ hN => ⟨B, le_growth B, h _ _ _ _ hN⟩)
      (cutReduction_of_curve curveReduction) _ _ _ _ _
      (Finset.card_le_univ P.euler) G.dim_le G.format_ge (.mk G T F hz)

theorem signs_of_ordinary {E₀ : ℕ → ℕ} (hp : Primrec E₀) (h : OrdinaryEstimate E₀) :
    ∃ E : ℕ → ℕ, Primrec E ∧ ∀ (n m B q D : ℕ) (l : ℝ) (A : Product (Fin n))
      (G : Chain A l m B) (a b : R n), (∀ x ∈ box a b, complexify x ∈ A.K 1) →
      ∀ v : R n → R q, (∀ i, Output G (box a b) B (fun x => v x i)) →
      ∀ (X : Type*) [TopologicalSpace X] (w : box a b → X) (S : Set X),
        Continuous w → S ⊆ range w → SignBudget (fun x : box a b => v x.val) (w ⁻¹' S) D →
        ENat.card (ConnectedComponents S) ≤ ((D+2)^E B : ℕ) := by
  obtain ⟨E, he, hE⟩ := product_of_ordinary hp h
  refine ⟨signExponent E, signExponent_primrec he, ?_⟩
  intro n m B q D l A G a b hK v hv X _ w S hw hs hb
  exact Chain.sign_bound hw hs hK hv hb (hE n _ B)

end
end SharpLN.Annular
