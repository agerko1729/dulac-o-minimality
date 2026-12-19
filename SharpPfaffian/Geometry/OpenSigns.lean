module

public import SharpPfaffian.Geometry.SignStrata
public import SharpPfaffian.Geometry.Tabulation
import all SharpLN.DistanceLevels
import all SharpLN.OpenBlocks

@[expose] public section

/-!
# Tables of open semialgebraic restrictions

The distance-level argument of `SharpLN.DistanceLevels` also
works for a closed unbounded missing set, since Euclidean
space is proper. Use the compact exhaustions of
`SharpLN.OpenBlocks` on the unrestricted discrepancy.
-/

namespace SharpLN.Triangular

open LN Presentation Set SmoothSA FiberDescent Metric MvPolynomial Ordinary

set_option autoImplicit false

noncomputable section

variable {m d F D : ℕ}

theorem closed_distance_levels {K : Set (RealSpace m)} (hc : IsClosed K) (hs : Signs K d) (hn : K.Nonempty) :
    LevelCosts (fun x => infDist x K) (distanceCost m d) := by
  let Y : Set (PairVars m → ℝ) := (fun z => z ∘ Sum.inr) ⁻¹' K
  have hY : SignBudget id Y d := pair_right.budget hs
  refine ⟨continuous_infDist_pt _,fun r => ?_,fun r => ?_⟩
  · have he : {x | infDist x K ≤ r} = existsBlock (Y ∩ {z | spanDist z ≤ r}) := by
      ext x
      constructor
      · intro hx
        obtain ⟨y,hy,h⟩ := hc.exists_infDist_eq_dist hn x
        exact ⟨y,hy,h.ge.trans hx⟩
      · rintro ⟨y,hy,hr⟩
        exact (infDist_le_dist_of_mem (x := x) (show y ∈ K from hy)).trans hr
    rw [he]
    exact exists_pair (budget_inter hY (spanDist_le _))
  · have he : {x | r ≤ infDist x K} = (existsBlock (Y ∩ {z | spanDist z < r}))ᶜ := by
      ext x
      change r ≤ infDist x K ↔ ¬ ∃ y ∈ K, dist x y < r
      rw [← infDist_lt_iff hn,not_lt]
    rw [he]
    exact (exists_pair (budget_inter hY (spanDist_lt _))).compl

theorem exclude_closed {K : Set (RealSpace m)} (hc : IsClosed K) (hs : Signs K d) :
    ∃ f, LevelCosts f (distanceCost m d) ∧ ∀ x, 0 < f x ↔ x ∉ K := by
  rcases K.eq_empty_or_nonempty with he | hn
  · refine ⟨fun _ => 1,⟨continuous_const,?_,?_⟩,by simp [he]⟩ <;>
      exact fun _ => ⟨∅,by simp,by simp,fun _ _ _ => Iff.rfl⟩
  · exact ⟨_,closed_distance_levels hc hs hn,fun _ => (hc.notMem_iff_infDist_pos hn).symm⟩

theorem open_table {W : Set (RealSpace m)} (P : Model W) (ho : IsOpen W)
    (hs : Signs W d) (hr : SignKernels P D) (hm : m ≤ F) (hF : 1 ≤ F) :
    table compress (sources SignBlocks) m (W ∩ P.locus m) (F+F)
      (2 * atomDegree signPower F (D+distanceCost m d)) := by
  let X := W ∩ P.locus m
  obtain ⟨f,hf,hf'⟩ := exclude_closed ho.isClosed_compl hs.compl
  have he (x) : 0 < f x ↔ x ∈ W := by simpa using hf' x
  let K (i : ℕ) := supportAt f hf.continuous i
  have hK (i : ℕ) : (K i : Set (RealSpace m)) ⊆ W := fun _ hx => (he _).mp (supportAt_pos i hx)
  let p (i : ℕ) : Compact m := ⟨(K i : Set (RealSpace m)) ∩ P.locus m,P.compact m (K i).isCompact (hK i)⟩
  have hmono : Monotone p := fun _ _ hij _ hx => ⟨supportAt_mono hij hx.1,hx.2⟩
  have hX : ⋃ i, (p i : Set (RealSpace m)) = X := by
    refine Subset.antisymm (iUnion_subset fun i => inter_subset_inter_left _ (hK i)) ?_
    intro x hx
    obtain ⟨i,hi⟩ := supportAt_covers (hf := hf.continuous) ((he _).mpr hx.1)
    exact mem_iUnion_of_mem i ⟨hi,hx.2⟩
  have hcost (i : ℕ) : sources SignBlocks m (p i : Set (RealSpace m)) F (D+distanceCost m d+2*F+3) :=
    ⟨hm,W,P.locus m,1,max m m,max 1 D,2*m+2+distanceCost m d,K i,.block (.block P hr),
      hF,by omega,by omega,by omega,hK i,(signs_box _ _).inter (hf.upper _),rfl⟩
  have htable : table compress (sources SignBlocks) m (closure X) (F+F)
      (atomDegree signPower F (D+distanceCost m d)) := by
    rw [← recover X]
    exact table_leaf (by omega) (sign_sources.compressed hmono hcost hX)
  have hneg := sign_sources.closed_signs (D := D+distanceCost m d) hm
    (isClosed_le hf.continuous continuous_const) ((hf.lower 0).mono (by omega))
  have hdiff : X = closure X \ {x | f x ≤ 0} := by
    ext x
    change x ∈ X ↔ x ∈ closure X ∧ ¬ f x ≤ 0
    rw [not_le,he]
    exact ⟨fun hx => ⟨subset_closure hx,hx.1⟩,
      fun hx => (Set.ext_iff.mp (P.closed_on m) _).mpr ⟨hx.1,fun hz => hz.2 hx.2⟩⟩
  have ht := table_diff htable hneg
  rw [← hdiff] at ht
  exact ht

end
end SharpLN.Triangular
