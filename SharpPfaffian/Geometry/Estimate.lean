module

public import SharpPfaffian.Geometry.Descent

@[expose] public section

/-!
# A uniform exponent for triangular products

The format of each test passed to an earlier prefix depends only
on its original format, independently of base component estimates.
The base exponent is read only at the end of the descent.
-/

namespace SharpLN.Triangular

open LN Filtration ExpCrossing Set Function

set_option autoImplicit false

noncomputable section

variable {m : ℕ} {W : Set (RealSpace m)}

/-- Base inputs for the induction. Only the base test has a
component estimate. The cover and its exhaustions do not involve
the solutions of any of the equations. -/
structure Descent (P : Model W) (cost : ℕ → ℕ → Set (RealSpace m) → Prop)
    (u q e : ℕ → ℕ) : Prop where
  base : ∀ F D A, cost F D A → IsCompact A → A ⊆ W → b₀ A ≤ ((D+2)^e F : ℕ)
  cover : ∀ F D A, cost F D A → IsCompact A → A ⊆ W →
    ∃ s : Finset (Triangular.Patch P), s.card ≤ (D+2)^q F ∧ A = (⋃ T ∈ s, T.source) ∧
      ∀ T ∈ s, ∀ B : Finset (RealSpace m), (B : Set (RealSpace m)) ⊆ T.source →
        ∃ d U, d+2 ≤ (D+2)^q F ∧ cost (u F) d U ∧ IsCompact U ∧
          (B : Set (RealSpace m)) ⊆ U ∧ U ⊆ T.source

namespace Descent

variable {P : Model W} {cost : ℕ → ℕ → Set (RealSpace m) → Prop} {u q e : ℕ → ℕ}

private theorem reserve {j Q E q : ℕ} (hq : q ≤ Q) :
    q * (1 + (2*(Q+1))^j*(E+1)) ≤ (2*(Q+1))^(j+1)*(E+1) := by
  have hp : 0 < (2*(Q+1))^j*(E+1) := by positivity
  calc
    _ ≤ (Q+1) * (2*((2*(Q+1))^j*(E+1))) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by rw [pow_succ]; ring

theorem boundWithin (h : Descent P cost u q e) {j F D Q E : ℕ} (hj : j ≤ m)
    (hq : ∀ i ≤ j, q ((u^[i]) F) ≤ Q) (he : e ((u^[j]) F) ≤ E)
    {A : Set (RealSpace m)} (hA : cost F D A) (hk : IsCompact A) (hs : A ⊆ W) :
    b₀ (A ∩ P.locus j) ≤ ((D+2)^((2*(Q+1))^j*(E+1)) : ℕ) := by
  induction j generalizing F D A with
  | zero =>
    rw [P.locus_zero,inter_univ,pow_zero,one_mul]
    apply (h.base _ _ _ hA hk hs).trans
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) (he.trans (Nat.le_succ _)))
  | succ j ih =>
    let a : Fin m := ⟨j,by omega⟩
    obtain ⟨s,hn,hcov,hex⟩ := h.cover _ _ _ hA hk hs
    let Z := ((D+2)^q F)^((2*(Q+1))^j*(E+1))
    have hb (T : Triangular.Patch P) (hT : T ∈ s) : b₀ (T.carrier j) ≤ Z := by
      apply component_exhaustion
      intro B hB
      obtain ⟨d,U,hd,hU,hu,hsU,hUT⟩ := hex T hT B (hB.trans inter_subset_left)
      refine ⟨U ∩ P.locus j, subset_inter hsU (hB.trans inter_subset_right),
        inter_subset_inter_left _ hUT, ?_⟩
      have hq' (i : ℕ) (hi : i ≤ j) : q ((u^[i]) (u F)) ≤ Q := hq (i+1) (by omega)
      exact (ih (by omega) hq' he hU hu (hUT.trans T.subset)).trans
        (Nat.cast_le.mpr (Nat.pow_le_pow_left hd _))
    have hnum : s.card * Z ≤ (D+2)^((2*(Q+1))^(j+1)*(E+1)) := calc
      _ ≤ (D+2)^q F * Z := Nat.mul_le_mul_right Z hn
      _ = (D+2)^(q F * (1+(2*(Q+1))^j*(E+1))) := by
        rw [mul_add,mul_one,pow_add,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (reserve (hq 0 (by omega)))
    calc
      _ ≤ ∑ T ∈ s, b₀ (T.carrier j) := prefix_step P a hk s hcov
      _ ≤ ∑ _T ∈ s, (Z : ℕ∞) := Finset.sum_le_sum hb
      _ = ((s.card * Z : ℕ) : ℕ∞) := by simp
      _ ≤ _ := Nat.cast_le.mpr hnum

/-- The same bound applies to every prefix. The only format
at which the monotone base estimate is needed is `(u^[F]) F`. -/
theorem bound (h : Descent P cost u q e)
    (hu : ∀ F, F ≤ u F) (hq : Monotone q) (he : Monotone e)
    {j F D : ℕ} (hj : j ≤ m) (hf : j ≤ F)
    {A : Set (RealSpace m)} (hA : cost F D A) (hk : IsCompact A) (hs : A ⊆ W) :
    b₀ (A ∩ P.locus j) ≤ ((D+2)^exponent u q e F F : ℕ) := by
  have hm : Monotone (fun i => (u^[i]) F) := monotone_nat_of_le_succ fun i => by
    rw [Function.iterate_succ_apply']
    exact hu _
  let H := (u^[F]) F
  have hh := h.boundWithin hj (fun i hi => hq (hm (hi.trans hf))) (he (hm hf)) hA hk hs
  refine hh.trans (Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) ?_))
  exact Nat.mul_le_mul_right (e H+1) (Nat.pow_le_pow_right (by omega) hf)

end Descent

theorem estimate_primrec {u q e : ℕ → ℕ} (hu : Primrec u) (hq : Primrec q) (he : Primrec e) :
    Primrec (fun F => exponent u q e F F) := (exponent_primrec hu hq he).comp .id .id

end
end SharpLN.Triangular
