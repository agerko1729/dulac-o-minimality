module

public import SharpLN.SemialgebraicFibers
import SharpLN.PolyMinima
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Isolated points of sign conditions

At a point with exactly `r` nonzero tests, the elementary symmetric
polynomial of order `r + 1` in the squared tests vanishes. If the
point is isolated in a set determined by the signs, this polynomial
is positive on a punctured neighborhood. The order has at most
`D + 1` possibilities, regardless of the Boolean expression.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SharpLN.FiberDescent

open Set Filter MvPolynomial
open scoped Topology

/-- Points isolated in the relative topology of `S`. -/
def isolated {X : Type*} [TopologicalSpace X] (S : Set X) : Set X :=
  {x | x ∈ S ∧ ∀ᶠ y in 𝓝 x, y ∈ S → y = x}

variable {m D : ℕ}

/-- Order-`k` elementary symmetric polynomial in the squared tests. -/
def signDetector (s : Finset (MvPolynomial (Fin m) ℝ)) (k : ℕ) :
    MvPolynomial (Fin m) ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ p ∈ t, p ^ 2

theorem signDetector_degree {s : Finset (MvPolynomial (Fin m) ℝ)}
    (hn : s.card ≤ D) (hd : ∀ p ∈ s, p.totalDegree ≤ D) (k : ℕ) :
    (signDetector s k).totalDegree ≤ 2 * D ^ 2 := by
  apply totalDegree_finsetSum_le
  intro t ht
  have hts := (Finset.mem_powersetCard.mp ht).1
  calc
    _ ≤ ∑ p ∈ t, (p ^ 2).totalDegree := totalDegree_finsetProd t _
    _ ≤ ∑ _p ∈ t, 2 * D := Finset.sum_le_sum fun p hp =>
      (totalDegree_pow p 2).trans (Nat.mul_le_mul_left _ (hd p (hts hp)))
    _ = t.card * (2 * D) := by simp
    _ ≤ D * (2 * D) := Nat.mul_le_mul_right _ ((Finset.card_le_card hts).trans hn)
    _ = 2 * D ^ 2 := by rw [pow_two, mul_left_comm]

theorem eval_signDetector (s : Finset (MvPolynomial (Fin m) ℝ))
    (k : ℕ) (x : Fin m → ℝ) :
    eval x (signDetector s k) = ∑ t ∈ s.powersetCard k, ∏ p ∈ t, (eval x p) ^ 2 := by
  simp [signDetector, map_sum, map_prod]

theorem detector_zero (s : Finset (MvPolynomial (Fin m) ℝ)) (x : Fin m → ℝ) {k : ℕ}
    (hk : (s.filter fun p => eval x p ≠ 0).card < k) :
    eval x (signDetector s k) = 0 := by
  classical
  rw [eval_signDetector]
  apply Finset.sum_eq_zero
  intro t ht
  obtain ⟨hts, hr⟩ := Finset.mem_powersetCard.mp ht
  have hz : ∃ p ∈ t, eval x p = 0 := by
    by_contra! h
    have hs : t ⊆ s.filter (fun p => eval x p ≠ 0) :=
      fun p hp => Finset.mem_filter.mpr ⟨hts hp, h p hp⟩
    have := Finset.card_le_card hs
    omega
  obtain ⟨p, hp, hv⟩ := hz
  exact Finset.prod_eq_zero hp (by simp [hv])

theorem detector_pos {t s : Finset (MvPolynomial (Fin m) ℝ)}
    (ht : t ⊆ s) {y : Fin m → ℝ} (hn : ∀ p ∈ t, eval y p ≠ 0) :
    0 < eval y (signDetector s t.card) := by
  rw [eval_signDetector]
  apply Finset.sum_pos'
  · exact fun u _ => Finset.prod_nonneg fun p _ => sq_nonneg _
  · exact ⟨t, Finset.mem_powersetCard.mpr ⟨ht, rfl⟩,
      Finset.prod_pos fun p hp => sq_pos_of_ne_zero (hn p hp)⟩

theorem eventually_same_sign (x : Fin m → ℝ) (p : MvPolynomial (Fin m) ℝ)
    (hn : eval x p ≠ 0) :
    ∀ᶠ y in 𝓝 x, eval y p ≠ 0 ∧ (0 < eval x p ↔ 0 < eval y p) := by
  rcases lt_or_gt_of_ne hn with h | h
  · filter_upwards [p.continuous_eval.continuousAt.eventually_lt continuousAt_const h] with y hy
    exact ⟨hy.ne, iff_of_false (not_lt_of_ge h.le) (not_lt_of_ge hy.le)⟩
  · filter_upwards [continuousAt_const.eventually_lt p.continuous_eval.continuousAt h] with y hy
    exact ⟨hy.ne', iff_of_true h hy⟩

/-- Vanishing tests must separate any nearby distinct point, since
all other signs are locally unchanged. -/
theorem isolated_strict_min {S : Set (E m)} {s : Finset (MvPolynomial (Fin m) ℝ)}
    (htest : ∀ x y, (∀ p ∈ s, (0 < eval (coords x) p ↔ 0 < eval (coords y) p) ∧
      (eval (coords x) p = 0 ↔ eval (coords y) p = 0)) → (x ∈ S ↔ y ∈ S))
    {x : E m} (hx : x ∈ isolated S) :
    ∃ k ≤ s.card, ∀ᶠ y in 𝓝[≠] (coords x),
      eval (coords x) (signDetector s (k + 1)) < eval y (signDetector s (k + 1)) := by
  classical
  let a := coords x
  let T := s.filter fun p => eval a p ≠ 0
  refine ⟨T.card, Finset.card_filter_le _ _, ?_⟩
  have he : ∀ᶠ y in 𝓝 a, ∀ p ∈ T, eval y p ≠ 0 ∧ (0 < eval a p ↔ 0 < eval y p) :=
    (eventually_all_finset T).mpr fun p hp =>
      eventually_same_sign a p (Finset.mem_filter.mp hp).2
  let u := (PiLp.homeomorph 2 (fun _ : Fin m => ℝ)).symm
  have hu : ∀ᶠ y in 𝓝 a, u y ∈ S → u y = x := u.continuous.tendsto a |>.eventually hx.2
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    hu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hS hne
  have hz : ∃ p ∈ s, p ∉ T ∧ eval y p ≠ 0 := by
    by_contra! hz
    have h : u y ∈ S := (htest x (u y) (by
      intro p hp
      change (0 < eval a p ↔ 0 < eval y p) ∧ (eval a p = 0 ↔ eval y p = 0)
      by_cases hpT : p ∈ T
      · exact ⟨(hy p hpT).2, iff_of_false (Finset.mem_filter.mp hpT).2 (hy p hpT).1⟩
      · have hn : eval a p = 0 := by simpa [T, hp] using hpT
        rw [hn, hz p hp hpT]
        exact ⟨Iff.rfl, Iff.rfl⟩)).mp hx.1
    exact hne (congrArg coords (hS h))
  obtain ⟨p, hp, hpT, hn⟩ := hz
  have ht : insert p T ⊆ s := Finset.insert_subset hp (Finset.filter_subset _ _)
  have hh : ∀ q ∈ insert p T, eval y q ≠ 0 := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hn
    · exact (hy q hq).1
  have pos := detector_pos ht hh
  rw [Finset.card_insert_of_notMem hpT] at pos
  exact (detector_zero s a (Nat.lt_succ_self _)).trans_lt pos

/-- The isolated points of any Boolean combination are covered by the
strict minima of at most `D + 1` polynomials. -/
theorem SignBudget.isolated_bound {S : Set (E m)}
    (h : SignBudget coords S D) :
    (isolated S).encard ≤ (((D + 1) * (2 * D ^ 2 + 2) ^ m : ℕ) : ℕ∞) := by
  obtain ⟨s, hn, hd, htest⟩ := h
  let U (j : Fin (D + 1)) := Minima.strict fun x => eval x (signDetector s (j.val + 1))
  have hs : coords '' isolated S ⊆ ⋃ i, U i := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk, hm⟩ := isolated_strict_min htest hx
    exact mem_iUnion_of_mem (⟨k, by omega⟩ : Fin (D + 1)) hm
  have hi : Function.Injective (@coords m) := (PiLp.homeomorph 2 (fun _ : Fin m => ℝ)).injective
  calc
    _ = (coords '' isolated S).encard := (hi.encard_image _).symm
    _ ≤ (⋃ i, U i).encard := encard_mono hs
    _ ≤ ∑ i, (U i).encard := by simpa using Finset.set_encard_biUnion_le Finset.univ U
    _ ≤ ∑ _i : Fin (D + 1), (((2 * D ^ 2 + 2) ^ m : ℕ) : ℕ∞) :=
      Finset.sum_le_sum fun i _ => Minima.polynomial_count m _ _ (signDetector_degree hn hd (i.val + 1))
    _ = _ := by simp

/-- A zero-dimensional open parametrization isolates its center. -/
theorem TangentChart.isolated {S : Set (E m)} {q : ℕ} {x : S}
    {L : E q →L[ℝ] E 0} {B : E m →L[ℝ] E q} {b : ℝ}
    (h : TangentChart S x L B b) : x.val ∈ isolated S := by
  obtain ⟨V, ho, hv⟩ := isOpen_induced_iff.mp h.image_open
  have hx : x ∈ Subtype.val ⁻¹' V := by
    rw [hv]
    exact ⟨0, h.zero_mem, h.center⟩
  refine ⟨x.property, ?_⟩
  filter_upwards [ho.mem_nhds hx] with y hy hyS
  have hv' : (⟨y, hyS⟩ : S) ∈ Subtype.val ⁻¹' V := hy
  rw [hv] at hv'
  obtain ⟨u, _, hu⟩ := hv'
  have he : u = 0 := by ext i; exact Fin.elim0 i
  rw [he, h.center] at hu
  exact congrArg Subtype.val hu.symm

/-- The base case of the fiber descent. The angle, differential
factorization and compactness bounds play no role at dimension zero. -/
theorem Presentation.zero_bound {q : ℕ} {b η : ℝ} {p : Piece m 0}
    (h : Presentation q b η D p) :
    p.source.encard ≤ (((D + 2) ^ (3 * m + 1) : ℕ) : ℕ∞) := by
  have hs : p.source ⊆ isolated p.source := by
    intro x hx
    obtain ⟨c⟩ := h.charts ⟨x, hx⟩
    exact c.isolated
  have hd : 2 * D ^ 2 + 2 ≤ (D + 2) ^ 3 := by nlinarith [Nat.zero_le (D ^ 3)]
  have hn : (D + 1) * (2 * D ^ 2 + 2) ^ m ≤ (D + 2) ^ (3 * m + 1) := by
    rw [pow_succ (D + 2), pow_mul, mul_comm (((D + 2) ^ 3) ^ m)]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hd m)
  apply ((encard_mono hs).trans h.piece_cost.isolated_bound).trans
  exact_mod_cast hn

end SharpLN.FiberDescent
