module

public import SharpLN.MultiDegree
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

/-!
# Simultaneous resolution of a finite sample

Disjoint compact localizations and a single nearby regular
target realize the sum of local multiplicities as the
cardinality of a sample of nonsingular solutions.
-/

namespace SharpLN.Annular.Multiplicity

open Set Filter Function Ray MeasureTheory
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type} [Fintype ι] {F : V ι → V ι} {U : Set (V ι)}

theorem sample (ho : IsOpen U) (hf : ∀ x ∈ U, ContDiffAt ℂ 2 F x)
    (s : Finset (V ι)) (hs : (↑s : Set _) ⊆ U ∩ isolated F) :
    ∃ y : V ι, ∃ a : Finset (V ι), (∀ z ∈ a, z ∈ U ∧ F z = y ∧ Injective (fderiv ℂ F z)) ∧
      a.card = ∑ x ∈ s, mult F x := by
  classical
  obtain ⟨W,hw,hd⟩ := s.finite_toSet.t2_separation
  have hall (x : ↥s) : ∃ K ⊆ U ∩ W x.val, Localizes F K x.val := by
    have hu := ho.mem_nhds (hs x.prop).1
    exact localizes_exists (hs x.prop).2 (Filter.Eventually.mono hu hf)
      (inter_mem hu ((hw _).2.mem_nhds (hw _).1))
  choose K hK hl using hall
  have hr : ∀ᵐ y ∂Measure.addHaar, ∀ i : ↥s, RegularTarget F (K i) y :=
    eventually_all.mpr fun i => ae_regularTarget (hl i).diff
  have hn : ∀ᶠ y in 𝓝 0, ∀ i : ↥s, RegularTarget F (K i) y →
      (fiber F (K i) y).Finite ∧ (fiber F (K i) y).ncard = mult F i.val :=
    eventually_all.mpr fun i => (hl i).multiplicity.2.2 _ (hl i)
  obtain ⟨y,hy,hr'⟩ := mem_closure_iff_nhds.mp (Measure.dense_of_ae hr 0) _ hn
  let A (i : ↥s) := fiber F (K i) y
  have ha (i : ↥s) : (A i).Finite := (hy i (hr' i)).1
  have he (i : ↥s) : (A i).ncard = mult F i.val := (hy i (hr' i)).2
  have hb : Pairwise (fun i j => Disjoint (A i) (A j)) := fun i j hij =>
    (hd i.prop j.prop (Subtype.val_injective.ne hij)).mono
      (fun _ hz => (hK i hz.1).2) (fun _ hz => (hK j hz.1).2)
  have hA := finite_iUnion ha
  refine ⟨y,hA.toFinset,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hA.mem_toFinset.mp hz)
    exact ⟨(hK i hi.1).1,hi.2,hr' i z hi⟩
  · rw [← ncard_eq_toFinset_card _ hA,ncard_iUnion_of_finite ha hb,finsum_eq_sum_of_fintype]
    simp_rw [he]
    exact Finset.sum_attach s _

theorem total {N : ℕ} (ho : IsOpen U) (hf : ∀ x ∈ U, ContDiffAt ℂ 2 F x)
    {S : Set (V ι)} (hs : S ⊆ U ∩ isolated F)
    (hb : ∀ (y : V ι) (a : Finset (V ι)),
      (∀ z ∈ a, z ∈ U ∧ F z = y ∧ Injective (fderiv ℂ F z)) → a.card ≤ N) :
    ∃ s : Finset (V ι), (↑s : Set _) = S ∧
      (∀ x ∈ s, 0 < mult F x ∧ HasMultiplicity F x (mult F x)) ∧ ∑ x ∈ s, mult F x ≤ N := by
  classical
  have hp (x : V ι) (hx : x ∈ S) : 0 < mult F x ∧ HasMultiplicity F x (mult F x) := by
    have hu := ho.mem_nhds (hs hx).1
    obtain ⟨K,_,hK⟩ := localizes_exists (hs hx).2 (Filter.Eventually.mono hu hf) hu
    exact hK.multiplicity
  have hsum (s : Finset (V ι)) (ht : (↑s : Set _) ⊆ S) : ∑ x ∈ s, mult F x ≤ N := by
    obtain ⟨y,a,ha,he⟩ := sample ho hf s (ht.trans hs)
    rw [← he]
    exact hb y a ha
  have hfin : S.Finite := by
    by_contra h
    obtain ⟨T,ht,ht',he⟩ := Set.Infinite.exists_subset_ncard_eq h (N+1)
    have hsub : (↑ht'.toFinset : Set _) ⊆ S := by simpa using ht
    have hle : T.ncard ≤ ∑ x ∈ ht'.toFinset, mult F x := by
      rw [ncard_eq_toFinset_card _ ht',Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun x hx => (hp x (hsub hx)).1
    have := hle.trans (hsum _ hsub)
    omega
  exact ⟨hfin.toFinset,hfin.coe_toFinset,fun x hx => hp x (hfin.mem_toFinset.mp hx),
    hsum _ (by simp)⟩

end
end SharpLN.Annular.Multiplicity
