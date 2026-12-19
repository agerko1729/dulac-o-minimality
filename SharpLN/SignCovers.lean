module

public import SharpLN.PolyLevels
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Sign conditions and finite covers

Pull a sign condition back to named polynomial outputs
and add strict domain constraints. Components reached by
a finite family of continuous maps satisfy an additive bound.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent

noncomputable section

open MvPolynomial Set

theorem SignBudget.constraints {α β σ τ κ : Type*} [Fintype κ] {u : α → σ → ℝ}
    {S : Set α} {D : ℕ} (hs : SignBudget u S D) (f : β → α) (v : β → τ → ℝ)
    (i : σ → τ) (j : κ → τ) (hv : ∀ x, v x ∘ i = u (f x)) :
    SignBudget v {x | f x ∈ S ∧ ∀ k, 0 < v x (j k)} (D + Fintype.card κ + 1) := by
  classical
  obtain ⟨P, hn, hd, he⟩ := hs
  let Q := P.image (rename i)
  let R := Finset.univ.image (fun k => X (j k) : κ → MvPolynomial τ ℝ)
  refine ⟨Q ∪ R, ?_, ?_, ?_⟩
  · have hq := (Finset.card_image_le (s := P) (f := rename i)).trans hn
    have hr : R.card ≤ Fintype.card κ := Finset.card_image_le
    have ht := Finset.card_union_le Q R
    change Q.card ≤ D at hq
    omega
  · intro p hp
    rcases Finset.mem_union.mp hp with hq | hr
    · obtain ⟨q, hm, rfl⟩ := Finset.mem_image.mp hq
      exact (totalDegree_rename_le _ _).trans ((hd q hm).trans (by omega))
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
      simp
  · intro x y h
    apply and_congr
    · apply he
      intro p hp
      have ht := h _ (Finset.mem_union_left R (Finset.mem_image_of_mem (rename i) hp))
      simpa only [eval_rename, hv] using ht
    · apply forall_congr'
      intro k
      have hk : X (j k) ∈ Q ∪ R :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      simpa only [eval_X] using (h _ hk).1

theorem components_of_cover {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)] (w : ∀ i, Y i → X)
    (hc : ∀ i, Continuous (w i)) (hs : ∀ x, ∃ i, x ∈ range (w i))
    {N : ℕ} (hN : ∀ i, ENat.card (ConnectedComponents (Y i)) ≤ (N : ℕ∞)) :
    ENat.card (ConnectedComponents X) ≤ (Fintype.card ι * N : ℕ) := by
  classical
  let f (i) := (hc i).connectedComponentsMap
  have hcover : (univ : Set (ConnectedComponents X)) ⊆ ⋃ i, range (f i) := by
    intro x _
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe x
    obtain ⟨i, z, rfl⟩ := hs y
    exact mem_iUnion_of_mem i ⟨ConnectedComponents.mk z, (hc i).connectedComponentsMap_mk _⟩
  have hb (i) : (range (f i)).encard ≤ (N : ℕ∞) := by
    rw [← image_univ]
    refine (encard_image_le _ _).trans ?_
    simpa only [encard_univ] using hN i
  calc
    _ = (univ : Set (ConnectedComponents X)).encard := by rw [encard_univ]
    _ ≤ (⋃ i, range (f i)).encard := encard_mono hcover
    _ ≤ ∑ i, (range (f i)).encard := by
      simpa using Finset.set_encard_biUnion_le Finset.univ (fun i => range (f i))
    _ ≤ ∑ _i : ι, (N : ℕ∞) := Finset.sum_le_sum fun i _ => hb i
    _ = _ := by simp

end

end SharpLN.FiberDescent
