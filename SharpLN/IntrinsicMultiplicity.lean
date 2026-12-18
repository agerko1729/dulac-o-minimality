module

public import SharpLN.IntrinsicCount
public import SharpLN.IntrinsicOpen
public import SharpLN.MultiAnnular
public import SharpLN.CellAtlas

@[expose] public section

/-!
# Multiplicities of isolated common zeros on an LN cell

Set point coordinates to zero and use the remaining
coordinates for the holomorphic germ. The cell is
open in these coordinates. A common regular target
shift realizes the sum of multiplicities in the cell
before any product charts are chosen.
-/

namespace SharpLN.LN.CellZeros

open Set Function Annular Multiplicity

noncomputable section

set_option autoImplicit false

def Estimate (E : ℕ → ℕ) : Prop :=
  ∀ (n m f t d : ℕ) (C : Cell n) (δ : ℝ) (G : LN.Chain (C.extend δ) m) (T : Test C m),
    C.orderedOnExtension δ → (C.extend δ).budget t → t ≤ f → G.Budget f →
    (∀ i, (T i).totalDegree ≤ d) → ∃ s : Finset (Space C.dim),
      (↑s : Set _) = C.intrinsic ∩ isolated (system G T) ∧
      (∀ x ∈ s, 0 < mult (system G T) x ∧ HasMultiplicity (system G T) x (mult (system G T) x)) ∧
      ∑ x ∈ s, mult (system G T) x ≤ (d+2)^E f

def exponent (V E : ℕ → ℕ) (f : ℕ) :=
  let k := Charts.budget V f
  k + E (FrameChart.format k f)

theorem exponent_primrec {V E : ℕ → ℕ} (hV : Primrec V) (hE : Primrec E) :
    Primrec (exponent V E) :=
  Primrec.nat_add.comp (Charts.budget_primrec hV)
    (hE.comp (FrameChart.format_primrec.comp (Charts.budget_primrec hV) .id))

theorem of_atlas {V E : ℕ → ℕ} (hv : Charts.Counts V) (h : ProductEstimate E) :
    Estimate (exponent V E) := by
  intro n m f t d C δ G T ho hc hc' hg ht
  let k := Charts.budget V f
  have ha : Charts.Atlas C δ k false :=
    Charts.normalize hv hg.pos hg.lt_one hg.gap ho hc hc' false
  have hu := Cell.intrinsic_open hg.pos hg.lt_one.le hc
  apply Multiplicity.total hu (fun _ hx => smooth G T (C.domain_subset_extend hg.pos hg.lt_one.le hx))
    Subset.rfl
  intro y a hs
  refine (atlas_count G T hg ht h ha y a hs).trans ?_
  have hk : k ≤ (d+2)^k := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  change k*(d+2)^E (FrameChart.format k f) ≤ (d+2)^(k+E (FrameChart.format k f))
  rw [pow_add]
  exact Nat.mul_le_mul_right _ hk

theorem of_ordinary {E : ℕ → ℕ} (hp : Primrec E) (h : OrdinaryEstimate E) :
    ∃ P, Primrec P ∧ Estimate P := by
  obtain ⟨P,pp,he⟩ := product_of_ordinary hp h
  exact ⟨_,exponent_primrec (Charts.countBound_primrec hp) pp,
    of_atlas (Charts.counts_of_ordinary (h 1)) he⟩

end
end SharpLN.LN.CellZeros

namespace SharpLN

theorem cell_multiplicities_of_fibers (h : FiberDescent.FactoredFiberBound) :
    ∃ E, Primrec E ∧ LN.CellZeros.Estimate E := by
  obtain ⟨E,hp,he⟩ := ordinary_of_fibers h
  exact LN.CellZeros.of_ordinary hp he

end SharpLN
