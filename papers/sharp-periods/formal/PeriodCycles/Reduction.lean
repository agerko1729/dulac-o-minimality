module

public import PeriodCycles.Branch

@[expose] public section

/-!
# Period graphs from compatible simplex charts

The two remaining inputs are independent. Geometry supplies
a finite product with compatible relative cycles and bounded
semialgebraic chart graphs. Analysis supplies the weighted
volume estimate in positive dimensions.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Boxes Volumes

variable {b a m N r : ℕ} {P : ℕ → ℕ}

/-- The size bounds the slot subdivision, the original
semialgebraic graphs and the number of different simplex
integrals. It places no bound on the class. -/
def Geometric : DataClass :=
  fun {_ _ _ N _} Z => ∀ y ∈ Z.domain, ∃ W, Z.covers y W ∧ Nonempty (ChainCharts Z.pairing W N)

def chainCost (P : ℕ → ℕ) (N : ℕ) := (2*N+3)*(simplexCost P N+3)

theorem chainCost_primrec (hp : Primrec P) : Primrec (chainCost P) :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .id) (.const _))
    (Primrec.nat_add.comp (simplexCost_primrec hp) (.const _))

theorem chainCost_mono (hp : Monotone P) : Monotone (chainCost P) :=
  fun _ _ h => Nat.mul_le_mul (by omega) (Nat.add_le_add_right (simplexCost_mono hp h) _)

theorem chainCost_large (P : ℕ → ℕ) (N : ℕ) : N+1 ≤ chainCost P N :=
  (by omega : N+1 ≤ 2*N+3) |>.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem Geometric.price {Z : Branch b a m N r} (h : Geometric Z) (hP : IntegralBound P) :
    Z.Price (chainCost P N) := by
  apply Z.price (chainCost_large _ _)
  intro y hy
  obtain ⟨W,hW,⟨T⟩⟩ := h y hy
  refine ⟨W,hW,T.count,fun i => (T.moments i).value,⟨T.comparison⟩,fun w => ?_⟩
  have hd := Z.dimension
  have hm := Z.coordinates
  have ht := T.count_le
  have hg := moment_cost T.moments w Z.out (by omega) hP
  rw [Fintype.card_fin] at hg
  refine hg.enlarge ?_ ?_
  · apply Nat.le_sub_of_add_le
    unfold chainCost
    nlinarith
  · have := Nat.mul_le_mul_right (simplexCost P N+2) (by omega : T.count*2 ≤ 2*N)
    unfold chainCost
    nlinarith

theorem of_integral_bound (hp : Primrec P) (hm : Monotone P) (hP : IntegralBound P) :
    Conclusion Geometric (chainCost P) :=
  conclusion (chainCost_primrec hp) (chainCost_mono hm) (chainCost_large P)
    (fun _ _ _ _ _ _ h => h.price hP)

/-- The reduction holds simultaneously in all dimensions,
for ordinary and relative scalar pairings. -/
def ReductionClaims : Prop :=
  ∀ W, Primrec W → Monotone W → WeightedBound W → Conclusion Geometric (chainCost (integralPrice W))

theorem cycle_reduction_verified : ReductionClaims :=
  fun _ hp hm h => of_integral_bound (integralPrice_primrec hp) (integralPrice_mono hm) h.integral

end SharpPeriods.Cycles
