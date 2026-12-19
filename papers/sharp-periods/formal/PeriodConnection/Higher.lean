module

public import PeriodConnection.Inverse
public import PeriodConnection.Split

@[expose] public section

/-!
# A simultaneous inverse at every higher cutoff

Split each higher monomial and solve its bounded part.
The extra fiber degree passes directly to the multipliers.
The parameter cost of the inverse is independent of the cutoff.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


namespace Pivot

variable {m d q : ℕ} (T : Pivot m d q)

def price (m d q : ℕ) := 1 + Fintype.card (Key m d q)

theorem preimage (k : ℕ) (i : Slot m (cutoff m d q+k) q) :
    ∃ u : Place m d q → Factors m q,
      (∀ a, Shape (fun z => u z a) (excess m d q+k) (price m d q)) ∧
      ∀ s ∈ T.regular, combine (columns (poly s)) (u (T.lift s)) = units i := by
  obtain ⟨j, r, hr, hi⟩ := split_units k i
  let v := extract (cutoff m d q) (units j)
  refine ⟨fun z a => r * T.response z v a, fun a => ?_, fun s hs => ?_⟩
  · have hh := (Shape.constant (a := 0) r hr).mul (T.response_shape v a)
    simpa only [price, zero_add, add_comm k] using hh
  · rw [combine_mul, T.response_solve s hs _ (units_degree j), ← hi]

/-- One choice of preimages works throughout the chart.
The fiber degree of the multipliers is smaller by d. -/
theorem solve_family {k b : ℕ} (u : Place m d q → Rows m q)
    (hu : ∀ i, Shape (fun z => u z i) (cutoff m d q+k) b) :
    ∃ v : Place m d q → Factors m q,
      (∀ a, Shape (fun z => v z a) (excess m d q+k) (b+price m d q)) ∧
      ∀ s ∈ T.regular, combine (columns (poly s)) (v (T.lift s)) = u (T.lift s) := by
  let H := cutoff m d q+k
  choose g hg he using T.preimage k
  let c := fun z => extract H (u z)
  refine ⟨fun z a => ∑ i, c z i • g i z a, fun a => ?_, fun s hs => ?_⟩
  · exact Shape.sum univ (fun i _ => Shape.scale ((hu i.1).coeff i.2.val) (hg i a))
  · let z := T.lift s
    change combine (columns (poly s)) (fun a => ∑ i, c z i • g i z a) = u z
    calc
      _ = ∑ i, c z i • combine (columns (poly s)) (g i z) := by
        simp only [combine, Finset.sum_smul, smul_assoc, Finset.smul_sum]
        rw [sum_comm]
      _ = reconstruct (c z) := by simp only [z, he _ s hs, reconstruct]
      _ = u z := reconstruct_extract _ fun i => (hu i).degree z

theorem solve_larger {n b : ℕ} (u : Place m d q → Rows m q) (hp : 0 < m+q)
    (hn : excess m d q ≤ n) (hu : ∀ i, Shape (fun z => u z i) (n+d) b) :
    ∃ v : Place m d q → Factors m q,
      (∀ a, Shape (fun z => v z a) n (b+price m d q)) ∧
      ∀ s ∈ T.regular, combine (columns (poly s)) (v (T.lift s)) = u (T.lift s) := by
  have he := cutoff_eq (d := d) hp
  have hk : n+d = cutoff m d q + (n-excess m d q) := by omega
  rw [hk] at hu
  simpa only [Nat.add_sub_of_le hn] using T.solve_family u hu

end Pivot

end SharpPeriods.Connection
