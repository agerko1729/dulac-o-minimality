module

public import PeriodWitness.Labels
public import PeriodWitness.Existence
public import PeriodLogic.Cutoff

@[expose] public section

/-!
# A bounded formula for a cover of the whole principal open
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart Horizontal MvPolynomial

variable {j t r b k s : ℕ} {n a : Fin t → ℕ}
  {P : CPoly j} {C : Ordinary.Numerators j r} {T : RealSpace k → ℝ}
  (h : Room b s) (hj : j ≤ s) (hr : r ≤ s) (hp : Integral s P) (hc : ∀ i t q, Integral s (C i t q))

include h hj hr hp hc

theorem covers_formula {W : RealSpace k → Sources n a j}
    (hw : ∀ i, SourceTerms b s (fun x => W x i)) (hT : RealTerm b 0 T) :
    Says b 35 (fun x => covers (W x) s P C (T x)) := by
  unfold covers
  apply Says.allComplexes (h.fin hj)
  intro m u x hx
  have he := Coordinates.of_name hx h.two
  have hv := (hp.term h 0).eval he h hj
  apply Says.imp ((hv.neZero h.two).up (by decide))
  apply Says.some
  intro i
  apply Says.complexes (h.fin (hw i).dim)
  intro q v y hy
  have hy' := Coordinates.of_name hy h.two
  have hi := (hw i).reindex (v ∘ u)
  exact (hi.lift hy' (hT.reindex (v ∘ u)) hp hc hr).conj ((hi.mapsTo hy' (he.reindex v)).up (by decide))

theorem formula (ht : t ≤ s) (hn : ∀ i, n i+a i ≤ s) (hT : RealTerm b 0 T) :
    Says b 36 (fun x => possible n a s P C (T x)) := by
  have hf : Says b 36 (fun x => ∃ p : Collection n a j, Logic.degree p s ∧
      covers (sources p) s P C (T x)) := by
    apply Says.polys h (entries_count ht hj hn) (fun i => hn i.1)
    intro m u p hq
    exact covers_formula h hj hr hp hc (source_terms h hj hn hq) (hT.reindex u)
  refine hf.iff fun x => ?_
  constructor
  · rintro ⟨p,hd,hg⟩
    exact ⟨sources p,sources_degree hd,hg⟩
  · rintro ⟨W,hW,hg⟩
    exact ⟨collection W,collection_degree hW,hg⟩

omit h

theorem effective (ht : t ≤ s) (hn : ∀ i, n i+a i ≤ s)
    (he : ∀ᶠ T : ℕ in Filter.atTop, possible n a s P C T) :
    possible n a s P C (Logic.scale s) := by
  have h := budget_room s
  have hz := (Written.coord (0 : Fin 1)).term (d := 0) h.two
  exact (formula h hj hr hp hc ht hn hz).at_scale (by decide) he

end SharpPeriods.Witness
