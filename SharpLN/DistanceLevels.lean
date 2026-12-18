module

public import SharpLN.ContactLabels
public import SharpLN.CompactPatchSigns

@[expose] public section

/-!
# Level bounds for distance from a compact semialgebraic set (§7.3)

A nearest point witnesses each closed sublevel. The open
distance test has the same cost, and its complement gives
the opposite closed level. For an empty set use a constant.
-/

namespace SharpLN.Presentation

open LN Set SmoothSA FiberDescent Metric MvPolynomial Ordinary

set_option autoImplicit false

noncomputable section

variable {m d : ℕ}

private theorem positive_budget {σ : Type} {v : (σ → ℝ) → RealSpace m}
    (h : BExprs 1 v) : SignBudget id {z | ∀ i, 0 < v z i} (m+1) := by
  classical
  choose p hp he using h
  refine ⟨Finset.univ.image p,Finset.card_image_le.trans (by simp),?_,?_⟩
  · intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact (hp i).trans (by omega)
  · intro x y h
    refine forall_congr' fun i => ?_
    simpa only [he,id_eq] using (h (p i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))).1

private def delta (z : PairVars m → ℝ) (i : Fin m) := z (.inl i) - z (.inr i)

private theorem delta_cost : BExprs 1 (delta (m := m)) :=
  fun i => (BExpr.var (.inl i : PairVars m)).sub (BExpr.var (.inr i : PairVars m))

private def spanDist (z : PairVars m → ℝ) := dist (z ∘ Sum.inl) (z ∘ Sum.inr)

private theorem spanDist_le (r : ℝ) : SignBudget id {z : PairVars m → ℝ | spanDist z ≤ r} (2*m+2) := by
  by_cases hr : 0 ≤ r
  · have he : {z : PairVars m → ℝ | spanDist z ≤ r} = delta ⁻¹' Icc (fun _ => -r) (fun _ => r) := by
      ext z
      simp only [mem_ofPred_eq,spanDist,dist_pi_le_iff hr,Real.dist_eq,abs_le,mem_preimage,mem_Icc]
      exact forall_and
    rw [he]
    exact delta_cost.budget (signs_box _ _)
  · have he : {z : PairVars m → ℝ | spanDist z ≤ r} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hr (dist_nonneg.trans h))
    rw [he]
    exact empty_budget

private theorem spanDist_lt (r : ℝ) : SignBudget id {z : PairVars m → ℝ | spanDist z < r} (2*m+2) := by
  by_cases hr : 0 < r
  · let f (z : PairVars m → ℝ) i := delta z i - (-r)
    let g (z : PairVars m → ℝ) i := r - delta z i
    have hf : BExprs 1 f := fun i => (delta_cost i).sub (BExpr.const _)
    have hg : BExprs 1 g := fun i => (BExpr.const _).sub (delta_cost i)
    have he : {z : PairVars m → ℝ | spanDist z < r} = {z | ∀ i, 0 < f z i} ∩ {z | ∀ i, 0 < g z i} := by
      ext z
      simp only [mem_ofPred_eq,spanDist,dist_pi_lt_iff hr,Real.dist_eq,abs_lt,mem_inter_iff,f,g,sub_pos]
      exact forall_and
    rw [he]
    exact budget_mono (budget_inter (positive_budget hf) (positive_budget hg)) (by omega)
  · have he : {z : PairVars m → ℝ | spanDist z < r} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hr (dist_nonneg.trans_lt h))
    rw [he]
    exact empty_budget

def distanceCost (m d : ℕ) := (d+(2*m+2)+2)^pairPower m

theorem distance_levels {K : Set (RealSpace m)} (hc : IsCompact K) (hs : Signs K d) (hn : K.Nonempty) :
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

theorem exclude_compact {K : Set (RealSpace m)} (hc : IsCompact K) (hs : Signs K d) :
    ∃ f, LevelCosts f (distanceCost m d) ∧ ∀ x, 0 < f x ↔ x ∉ K := by
  rcases K.eq_empty_or_nonempty with he | hn
  · refine ⟨fun _ => 1,⟨continuous_const,?_,?_⟩,by simp [he]⟩ <;>
      exact fun _ => ⟨∅,by simp,by simp,fun _ _ _ => Iff.rfl⟩
  · exact ⟨_,distance_levels hc hs hn,fun _ => (hc.isClosed.notMem_iff_infDist_pos hn).symm⟩

end

end SharpLN.Presentation
