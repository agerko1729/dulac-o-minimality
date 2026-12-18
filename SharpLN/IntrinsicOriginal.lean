module

public import SharpLN.IntrinsicMultiplicity
public import SharpLN.OriginalCost

@[expose] public section

/-!
# Cell zero counts with intrinsic chain data

An original presentation can be analytic within the
cell. Its frozen representative agrees identically in
intrinsic coordinates. The exponent uses a common bound
on the cell, the chain and the inverse extension gap.
-/

namespace SharpLN.LN.CellZeros

open Set Function Annular Multiplicity

noncomputable section

set_option autoImplicit false

variable {n m f : ℕ} {C : Cell n} {δ : ℝ}

def intrinsicSystem (G : OriginalCost.Family (C.extend δ) m) (T : Test C m)
    (z : Space C.dim) (i : Fin C.dim) : ℂ := onGraph (T i) G.value (C.pad z)

def OriginalEstimate (E : ℕ → ℕ) : Prop :=
  ∀ (n m f d : ℕ) (C : Cell n) (δ : ℝ) (G : OriginalCost.Family (C.extend δ) m) (T : Test C m),
    0 < δ → δ < 1 → 1/(1-δ) ≤ (f : ℝ) → C.orderedOnExtension δ →
    (∃ t ≤ (f : ℝ), OriginalCost.cell (C.extend δ) t) → G.weight ≤ f →
    (∀ i, (T i).totalDegree ≤ d) → ∃ s : Finset (Space C.dim),
      (↑s : Set _) = C.intrinsic ∩ isolated (intrinsicSystem G T) ∧
      (∀ x ∈ s, 0 < mult (intrinsicSystem G T) x ∧
        HasMultiplicity (intrinsicSystem G T) x (mult (intrinsicSystem G T) x)) ∧
      ∑ x ∈ s, mult (intrinsicSystem G T) x ≤ (d+2)^E f

theorem original_of_estimate {E : ℕ → ℕ} (h : Estimate E) :
    OriginalEstimate (E ∘ Individual.bound) := by
  rintro n m f d C δ G T hp hl hg ho ⟨t,ht,hc⟩ hw hd
  have hn : n ≤ f := by
    have hs : 0 ≤ ∑ i, ∑ j, ((G.rule i j).totalDegree + SharpLN.Polynomial.norm₁ (G.rule i j)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        add_nonneg (Nat.cast_nonneg _) (SharpLN.Polynomial.norm₁_nonneg _)
    apply (Nat.cast_le (α := ℝ)).mp
    unfold OriginalCost.Family.weight at hw
    linarith [G.sup_nonneg,Nat.cast_nonneg (α := ℝ) m]
  have hb := Individual.cell_budget (OriginalCost.cell_individual hc ht) hn le_rfl
  let Q := LN.Chain.ofWithin G.value G.rule G.supBound G.sup_nonneg hb G.bounded G.analytic G.eqn
  have hf : (f : ℝ) ≤ Individual.bound f := by
    exact_mod_cast (show f ≤ Individual.bound f by unfold Individual.bound; omega)
  have hQ : Q.Budget (Individual.bound f) := ⟨hp,hl,hg.trans hf,hw.trans hf⟩
  have he : system Q T = intrinsicSystem G T := by
    funext z i
    have hx : (C.extend δ).freeze (C.pad z) = C.pad z := by
      rw [show (C.extend δ).freeze = C.freeze by simp [Cell.freeze,Cell.mask_extend],
        ← Cell.pad_erase,Cell.erase_pad]
    change MvPolynomial.eval (Sum.elim (C.pad z) (G.value ((C.extend δ).freeze (C.pad z)))) (T i) = _
    rw [hx]
    rfl
  have hc' : Individual.total n f ≤ Individual.bound f :=
    (Individual.total_mono hn le_rfl).trans (by unfold Individual.bound; omega)
  rw [← he]
  exact h n m _ _ d C δ Q T ho hb hc' hQ hd

end
end SharpLN.LN.CellZeros

namespace SharpLN

theorem original_cell_multiplicities_of_fibers (h : FiberDescent.FactoredFiberBound) :
    ∃ E, Primrec E ∧ LN.CellZeros.OriginalEstimate E := by
  obtain ⟨E,hp,he⟩ := cell_multiplicities_of_fibers h
  exact ⟨_, hp.comp LN.Individual.bound_primrec, LN.CellZeros.original_of_estimate he⟩

end SharpLN
