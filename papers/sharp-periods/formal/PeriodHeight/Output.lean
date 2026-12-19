module

public import PeriodHeight.Moment
public import PeriodFlat.Output

@[expose] public section

/-!
# Arithmetic bounds on the moving numerator

The auxiliary volume uses the product of the lower labels.
Polynomial convolution computes its spatial coefficients
without denominators or real constants.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat.Volume Volumes

variable {m d q n l : ℕ} (f : Slot m d q → Fin n)

theorem coefficients_product {ι : Type} (g : ι → Fin q) (s : Finset ι) (e : Fin m →₀ ℕ) :
    ∃ p : Poly n, Good p s.card (((d+1)^m)^s.card) ∧
      ∀ x, eval x p = (∏ i ∈ s, poly (read f x) (g i)).coeff e := by
  classical
  induction s using Finset.induction_on generalizing e with
  | empty =>
    by_cases he : 0 = e
    · exact ⟨1, by simpa using Good.one, fun x => by simp [← he]⟩
    · exact ⟨0, Good.zero _ _, fun x => by simp [coeff_one, he]⟩
  | @insert i s hi ih =>
    choose u hu he using ih
    let P (t : Power m d) := if t.val ≤ e then X (f (g i,t)) * u (e-t.val) else 0
    have hP (t) : Good (P t) (s.card+1) (((d+1)^m)^s.card) := by
      apply Good.indicator
      simpa only [one_mul, add_comm 1] using (Good.coord (f (g i,t))).mul (hu (e-t.val))
    refine ⟨∑ t, P t, ?_, fun x => ?_⟩
    · rw [card_insert_of_notMem hi, pow_succ']
      exact (Good.sum _ (fun t _ => hP t)).mono le_rfl (Nat.mul_le_mul_right _ (powers_le ..))
    · rw [prod_insert hi, poly, Finset.sum_mul, coeff_sum, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [coeff_monomial_mul']
      by_cases h : t.val ≤ e
      · rw [ite_eq_left h, show P _ = _ from ite_eq_left h, map_mul, eval_X, he]
        rfl
      · simp only [P, ite_eq_right h, map_zero]

def outSize (m d l : ℕ) := ((d+1)^m)^(l+1)

theorem output :
    ∃ L : Values m d l, (∀ i, Good (L i) (l+1) (outSize m d l)) ∧
      ∀ x, eval x (denom m d l) ≠ 0 → decode x ∈ admissible m d l →
        approximation (decode x) = pairing L x (moments x) := by
  have hc (i : States m d (l+2)) :=
    coefficients_product (idx m d l) (Fin.castSucc : Fin (l+1) → Fin (l+2)) univ i.val
  simp only [card_univ, Fintype.card_fin, decoded] at hc
  choose L hL he using hc
  refine ⟨L ∘ (number m d l).symm, fun i => hL _, fun x hx ha => ?_⟩
  let T := based _ x (minor_at hx)
  have hs : decode x ∈ T.regular := based_regular _ x (minor_at hx)
  let μ := Transport.functional T.unit_fields hs (Transport.admissible_boundary ha)
  let p := Transport.volumePoly (decode x)
  have hk : p.totalDegree ≤ cutoff m d (l+2) :=
    (Transport.volumePoly_degree _).trans (Nat.mul_le_mul_right _ (by omega))
  rw [Transport.volume_moment ha]
  change μ p = _
  rw [linear_expand _ hk μ]
  symm
  unfold pairing
  simp only [Function.comp_apply, he, moments]
  exact (number m d l).symm.sum_comp (fun k => p.coeff k.val * μ (mon k))

end SharpPeriods.Height
