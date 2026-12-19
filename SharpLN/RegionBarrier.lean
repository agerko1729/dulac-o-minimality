module

public import SharpLN.SignRegions

/-!
# A polynomial barrier for a sign region

In the closure of a realized sign condition a point can leave
the region only when a previously nonzero test vanishes.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN

open SmoothSA MvPolynomial Set

noncomputable section

variable {m D F : ℕ}

def SmoothSA.Barrier (D : ℕ) (S : Set (Space m)) : Prop :=
  ∃ p : Pol m, p.totalDegree ≤ D ∧ (∀ x ∈ S, 0 < eval x p) ∧
    (∀ x ∈ closure S, 0 < eval x p → x ∈ S)

theorem SmoothSA.Barrier.mono {S : Set (Space m)} (h : Barrier D S) (hf : D ≤ F) : Barrier F S := by
  obtain ⟨p,hd,hp,he⟩ := h
  exact ⟨p, hd.trans hf, hp, he⟩

namespace Delineation

open FiberDescent

theorem ListBound.barrier {s : Finset (Pol m)} (h : ListBound s D) (x : Space m) :
    Barrier (2*D^2) (Delineation.region s x) := by
  classical
  let A := activeTests s x
  let W := ∏ p ∈ A, p^2
  have hc : A.card ≤ D := (Finset.card_filter_le _ _).trans h.card
  have he (y : Space m) : eval y W = ∏ p ∈ A, (eval y p)^2 := by simp [W]
  refine ⟨W, ?_, ?_, ?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _p ∈ A, 2*D := Finset.sum_le_sum fun p hp =>
        (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h.degree p (Finset.mem_filter.mp hp).1))
      _ = A.card * (2*D) := by simp
      _ ≤ D * (2*D) := Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  · intro y hy
    rw [he]
    apply Finset.prod_pos
    intro p hp
    obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
    exact sq_pos_of_ne_zero ((hy p hp).2.not.mp hn)
  · intro y hy hw p hp
    have hin : ∀ z ∈ Delineation.region s x, SignsEq (eval x p) (eval z p) := fun _ hz => hz p hp
    have hne (hn : eval x p ≠ 0) : eval y p ≠ 0 := by
      have hm : p ∈ A := Finset.mem_filter.mpr ⟨hp,hn⟩
      rw [he] at hw
      exact fun hz => hw.ne' (Finset.prod_eq_zero hm (by simp [hz]))
    rcases lt_trichotomy (eval x p) 0 with hn | hz | hpos
    · have hh : eval y p ≤ 0 := closure_minimal
        (fun z h => ((hin z h).neg_iff.mp hn).le) (isClosed_le (coeff_cont p) continuous_const) hy
      exact ⟨iff_of_false hn.not_gt (not_lt.mpr hh), iff_of_false hn.ne (hne hn.ne)⟩
    · have hh : eval y p = 0 := closure_minimal
        (fun z h => (hin z h).2.mp hz) (isClosed_eq (coeff_cont p) continuous_const) hy
      simp [hz, hh]
    · have hh : 0 ≤ eval y p := closure_minimal
        (fun z h => ((hin z h).1.mp hpos).le) (isClosed_le continuous_const (coeff_cont p)) hy
      have hh' := lt_of_le_of_ne hh (hne hpos.ne').symm
      exact ⟨iff_of_true hpos hh', iff_of_false hpos.ne' hh'.ne'⟩

end Delineation

end
end SharpLN
