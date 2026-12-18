import AbelFormalization.PaperRankFullHermiteValue
import Short.HermiteBound

noncomputable section
namespace AbelFormalization

open Filter
variable {m p : ℕ} {ι : Type*}

/-- The rank variables consist of centers, positive-order coefficients,
and Abel times, in that order. -/
def jetAssignment {d : ℕ} (A : ℝ → ℝ) (s : Fin m → ℕ → ℝ)
    (Y : Fin m → Fin d → ℕ → ℝ) :
    ClusterOperationSymbol (Fin m) (fun _ => d) → Hyperreal
  | Sum.inl i => Hyperreal.ofSeq (s i)
  | Sum.inr (Sum.inl ⟨i,r⟩) => Hyperreal.ofSeq (Y i r)
  | Sum.inr (Sum.inr i) => Hyperreal.ofSeq (fun n => A (s i n))

theorem paperRankHermitePositiveDerivativeCount_pos (S : Finset (ι × ℕ)) :
    0 < paperRankHermitePositiveDerivativeCount S := by
  classical
  have h : 2 ≤ paperRankHermiteCoefficientCount S := by
    change paperRankHermiteNodeMultiplicity S none ≤
      ∑ i : Option (Fin S.card), paperRankHermiteNodeMultiplicity S i
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have h' := paperRankHermitePositiveDerivativeCount_add_one S
  omega

/-- Reindex the full interpolation data. The zero node identifies the
constant coefficient with the Abel time at its center. -/
theorem exists_jetAssignment_hermite {A : ℝ → ℝ}
    (D : RestrictedBox p) (representative : ι → Fin m)
    (offset : ι → D.analyticNearClosedBoxSubalgebra)
    (S : Finset (ι × ℕ)) {B X0 K K0 u0 ε Kr : ℝ} {F G : ℂ → ℂ}
    (H : FullHermiteLemmaSpec A B (paperRankHermiteNodeMultiplicity S)
      X0 K K0 u0 ε Kr (fun _ => F) G)
    (hB : 0 < B) (sw : ℕ → PaperRankParameterSpace m p)
    (hs : ∀ i, Tendsto (fun n => (sw n).1 i) atTop atTop)
    (hb : ∀ n (j : Fin S.card),
      |(offset (restrictedJetEnumeration S j).1 : RestrictedBoxSpace p → ℝ) (sw n).2| ≤ B) :
    ∃ Y : Fin m → Fin (paperRankHermitePositiveDerivativeCount S) → ℕ → ℝ,
      (∀ i, jetEstimate A (fun n => (sw n).1 i) (Y i)) ∧
      ∀ z, jetAssignment A (fun i n => (sw n).1 i) Y
        (paperRankRetainedFlatHermiteEquiv m (paperRankHermitePositiveDerivativeCount S) z) =
        Hyperreal.ofSeq (fun n => paperRankFullHermiteRetainedValue D representative offset
          S B F (sw n) z) := by
  let d := paperRankHermitePositiveDerivativeCount S
  let s := fun i n => (sw n).1 i
  let δ := fun i n j => (paperRankHermiteNodes D representative offset S i (sw n).2 j : ℂ)
  let Y := fun i (r : Fin d) n => (abelHermiteCoeff (fun _ => F) B
    (paperRankHermiteNodeMultiplicity S) (s i n) (δ i n) (r.val+1)).re
  have hδ (i : Fin m) (n : ℕ) : δ i n ∈ hermiteNodeNeighborhood B := by
    apply H.family.neighborhood_contains
    rintro (_|j)
    · simpa [δ] using hB.le
    · simp only [δ,Complex.norm_real,Real.norm_eq_abs]
      dsimp [paperRankHermiteNodes]
      split_ifs
      · exact hb n j
      · simpa using hB.le
  refine ⟨Y, ?_, ?_⟩
  · intro i
    exact H.jetEstimate (paperRankHermitePositiveDerivativeCount_add_one S) (hs i)
      (Eventually.of_forall (hδ i))
  have he (z : ClusterOperationSymbol (Fin m) (fun _ => d)) :
      jetAssignment A s Y z =
        Hyperreal.ofSeq (fun n => paperRankHermiteCoefficientBlockValue D representative
          offset S (Fin 0) (Fin m) (paperRankAllCoefficientBlockEquiv m)
            B (fun _ => F) (sw n) z) := by
    rcases z with i | (⟨i,r⟩ | i)
    · rfl
    · rfl
    · apply Germ.coe_eq.mpr
      apply Eventually.filter_mono Nat.hyperfilter_le_atTop
      filter_upwards [(hs i).eventually (eventually_gt_atTop X0)] with n hn
      change A (s i n) = (abelHermiteCoeff (fun _ => F) B
        (paperRankHermiteNodeMultiplicity S) (s i n) (δ i n) 0).re
      rw [H.family.constant_coefficient (s i n) hn (δ i n) (hδ i n)
        none (by simp [δ]) (by simp [paperRankHermiteNodeMultiplicity])]
      rfl
  exact fun z => he (paperRankRetainedFlatHermiteEquiv m d z)

end AbelFormalization
