module

public import SharpLN.MultiSample
public import SharpLN.MultiExpanded
public import SharpLN.LNExpReduction

@[expose] public section

/-!
# Multiplicity bound for products of discs and annuli

The sum in Theorem 4.1 of the manuscript runs over
isolated zeros of the ambient holomorphic germ,
including points on the counting boundary. Inner
radii may vanish, in which case the axis is omitted.
-/

namespace SharpLN.Annular

open Multiplicity Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

def MultiplicityEstimate (E : ℕ → ℕ) : Prop :=
  ∀ (n m B d : ℕ) (A : Product (Fin n)) (l : ℝ) (G : Chain A l m B) (T : Tests (Fin n) m d),
    ∃ s : Finset (Fin n → ℂ), (↑s : Set _) = {x | G.IsIsolatedZero T x} ∧
      (∀ x ∈ s, 0 < mult (G.system T) x ∧ HasMultiplicity (G.system T) x (mult (G.system T) x)) ∧
      ∑ x ∈ s, mult (G.system T) x ≤ (d+2)^E B

theorem multiplicities_of_products {E : ℕ → ℕ} (h : ProductEstimate E) :
    MultiplicityEstimate (E ∘ Multiplicity.budget) := by
  intro n m B d A l G T
  apply Multiplicity.total (A.isOpen_P (Dilation.ratio (buffer B)))
    (fun x hx => G.system_contDiffAt T 2 (expanded_subset G hx))
  · rintro x ⟨hx,hz,U,hu,he⟩
    exact ⟨A.K_subset_P (Dilation.greater (buffer_pos B)) hx,hz,Filter.Eventually.mono hu he⟩
  · exact expanded_count G T h

end
end SharpLN.Annular

namespace SharpLN

theorem multiplicities_of_fibers (h : FiberDescent.FactoredFiberBound) :
    ∃ E, Primrec E ∧ Annular.MultiplicityEstimate E := by
  obtain ⟨E,hp,he⟩ := annular_of_fibers h
  exact ⟨_,hp.comp Annular.Multiplicity.budget_primrec,Annular.multiplicities_of_products he⟩

end SharpLN
