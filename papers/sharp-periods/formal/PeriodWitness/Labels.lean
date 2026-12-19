module

public import PeriodWitness.Atlas
public import PeriodWitness.Frames

@[expose] public section

/-!
# Quantifying all source polynomials in one block
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart

variable {j t b k s : ℕ} {n a : Fin t → ℕ}

abbrev Entries (n a : Fin t → ℕ) (j : ℕ) := Σ i, Fin (n i+a i) ⊕ (Fin j × Bool)

def dimension (i : Entries n a j) := n i.1 + a i.1

theorem entries_count (ht : t ≤ s) (hj : j ≤ s) (hn : ∀ i, n i+a i ≤ s) :
    Fintype.card (Entries n a j) ≤ labels s := by
  simp only [Entries,Fintype.card_sigma,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  calc
    _ ≤ ∑ _ : Fin t, (s+s*2) := Finset.sum_le_sum fun i _ => by have := hn i; omega
    _ = t*(s+s*2) := by simp
    _ ≤ s*(s+s*2) := Nat.mul_le_mul_right _ ht
    _ ≤ 4*s+4*s^2+4*s^3 := by ring_nf; omega
    _ ≤ _ := labels_large s

abbrev Collection (n a : Fin t → ℕ) (j : ℕ) := Polys (dimension (n := n) (a := a) (j := j))

def collection (W : Sources n a j) : Collection n a j := fun i =>
  i.2.elim (W i.1).eqs fun z => cond z.2 ((W i.1).map z.1).num ((W i.1).map z.1).den

def sources (p : Collection n a j) : Sources n a j := fun i =>
  ⟨fun q => p ⟨i,.inl q⟩,fun q => ⟨p ⟨i,.inr (q,true)⟩,p ⟨i,.inr (q,false)⟩⟩⟩

theorem sources_collection (W : Sources n a j) : sources (collection W) = W := rfl

theorem collection_degree {W : Sources n a j} (h : ∀ i, (W i).degree s) :
    Logic.degree (collection W) s := by
  rintro ⟨i, ( q | ⟨q, ( _ | _ )⟩ )⟩
  · exact (h i).1 q
  · exact ((h i).2 q).2
  · exact ((h i).2 q).1

theorem sources_degree {p : Collection n a j} (h : Logic.degree p s) (i : Fin t) :
    (sources p i).degree s :=
  ⟨fun q => h ⟨i,.inl q⟩,fun q => ⟨h ⟨i,.inr (q,true)⟩,h ⟨i,.inr (q,false)⟩⟩⟩

theorem source_terms (h : Room b s) (hj : j ≤ s) (hn : ∀ i, n i+a i ≤ s)
    {p : RealSpace k → Collection n a j} (hp : ∀ i, PolyTerm b s 0 (fun x => p x i)) (i : Fin t) :
    SourceTerms b s (fun x => sources (p x) i) :=
  ⟨h,hn i,hj,fun q => hp ⟨i,.inl q⟩,fun q => ⟨hp ⟨i,.inr (q,true)⟩,hp ⟨i,.inr (q,false)⟩⟩⟩

end SharpPeriods.Witness
