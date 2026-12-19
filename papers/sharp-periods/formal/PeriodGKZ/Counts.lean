module

public import PeriodGKZ.Laws
public import PeriodHeight.Lifts

@[expose] public section

/-!
# The initial degree estimate controls the dimension and the Euler weights
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GKZ

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat Flat.Volume Volumes

variable {m d l : ℕ}

theorem arity_le : arity m d l ≤ Height.deg m d (l+2) := by
  let f : Index m d l → Key m d (l+2) := fun i =>
    (i.1,⟨i.2.val, i.2.2.trans (Nat.le_mul_of_pos_left _ (by omega))⟩)
  have hi : Function.Injective f := by
    intro i j h
    exact Prod.ext (congrArg (fun x => x.1) h) (Subtype.ext (congrArg (fun x => x.2.val) h))
  have hh := Fintype.card_le_of_injective f hi
  unfold arity Height.deg Height.keyCount
  omega

theorem count_pos (m d l : ℕ) : 0 < rank m d l := by
  let a : States m d (l+2) := ⟨0,by simp⟩
  exact Fintype.card_pos_iff.mpr ⟨a⟩

theorem bound_power (i : Fin m) : cutoff m d (l+2) < rank m d l := by
  let f : Fin (cutoff m d (l+2)+1) → States m d (l+2) :=
    fun k => ⟨Finsupp.single i k.val,by rw [Finsupp.degree_single]; omega⟩
  have hi : Function.Injective f := by
    intro k j h
    apply Fin.ext
    simpa [f] using congrArg (fun x : States m d (l+2) => x.val i) h
  simpa [rank] using Fintype.card_le_of_injective f hi

theorem mult_le (h : Axis m l) (j : Slot m d l) : mult h j ≤ rank m d l := by
  obtain hj := ((index m d l).symm j).2.2
  cases h with
  | inl a =>
    have := count_pos m d l
    change (if ((index m d l).symm j).1 = a then 1 else 0) ≤ _
    split <;> omega
  | inr k =>
    have hb : d ≤ cutoff m d (l+2) := Nat.le_mul_of_pos_left _ (by omega)
    exact (Finsupp.le_degree _ _).trans (hj.trans (hb.trans (bound_power k).le))

theorem weight_le (s : Finset (J m d l)) (h : Axis m l) (u : J m d l) :
    activeWeight s h u ≤ 2*rank m d l := by
  unfold activeWeight
  split
  · cases h with
    | inl a =>
      have := count_pos m d l
      change 1 ≤ _
      omega
    | inr k =>
      have hv := ((number m d l).symm u).2
      have hw := (Finsupp.le_degree k ((number m d l).symm u).val).trans_lt
        (hv.trans_lt (bound_power k))
      change 2*((((number m d l).symm u).val k)+1) ≤ _
      omega
  · omega

end SharpPeriods.GKZ
