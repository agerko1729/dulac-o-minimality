module

public import SharpLN.IntrinsicPull
public import SharpLN.ChartBounds

@[expose] public section

/-!
# Counting regular target preimages on an LN cell

The degree survives pullback. Sum the product bounds
over the finite complex atlas, choosing just one lift
of each sampled point in a chart.
-/

namespace SharpLN.LN.CellZeros

open Set Function Annular

noncomputable section

set_option autoImplicit false

variable {n m k f d : ℕ} {C : Cell n} {δ : ℝ} {E : ℕ → ℕ}
  (G : LN.Chain (C.extend δ) m) (T : Test C m)
  (hg : G.Budget f) (ht : ∀ i, (T i).totalDegree ≤ d) (h : ProductEstimate E)

include hg ht h in
theorem one_count (U : Charts.Member C δ k false) (y : Space C.dim) (s : Finset (Space C.dim))
    (hs : ∀ x ∈ s, C.pad x ∈ U.image ∧ system G T x = y ∧ Injective (fderiv ℂ (system G T) x)) :
    s.card ≤ (d+2)^E (FrameChart.format k f) := by
  classical
  have hx (x : ↥s) : ∃ z ∈ (Refinement.product U.axes).K 1, chart U z = x.val := by
    obtain ⟨z,hz,_,he⟩ := (hs x.val x.prop).1
    exact ⟨z,hz,(congrArg C.erase he).trans (C.erase_pad _)⟩
  choose z hz he using hx
  have hi : Injective z := by
    intro a b hab
    exact Subtype.ext ((he a).symm.trans ((congrArg (chart U) hab).trans (he b)))
  let Q := U.chart.pull (fromOriginal G hg)
  let F := Finset.univ.image z
  have hr : ∀ x ∈ F, Q.IsRegularZero (tests T U ht y) x := by
    rintro x hz'
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz'
    apply lifts_regular G T U hg ht y (hz a)
    · rw [he]
      exact (hs a.val a.prop).2.1
    · rw [he]
      exact (hs a.val a.prop).2.2
  have hh := h _ _ _ _ _ (.mk Q (tests T U ht y) F hr)
  simp only [F,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_coe] at hh
  exact_mod_cast hh

include hg ht h in
theorem atlas_count (a : Charts.Atlas C δ k false) (y : Space C.dim) (s : Finset (Space C.dim))
    (hs : ∀ x ∈ s, x ∈ C.intrinsic ∧ system G T x = y ∧ Injective (fderiv ℂ (system G T) x)) :
    s.card ≤ k*(d+2)^E (FrameChart.format k f) := by
  classical
  obtain ⟨A,hA,ha⟩ := a
  let t (U : Charts.Member C δ k false) := s.filter (fun x => C.pad x ∈ U.image)
  have hx (U : Charts.Member C δ k false) : (t U).card ≤ (d+2)^E (FrameChart.format k f) := by
    apply one_count G T hg ht h U y
    intro x hx
    obtain ⟨hx,hU⟩ := Finset.mem_filter.mp hx
    exact ⟨hU,(hs _ hx).2⟩
  have hsub : s ⊆ A.biUnion t := by
    intro x hx
    obtain ⟨U,hU,hu⟩ := ha (C.pad x) (hs x hx).1 (by simp)
    exact Finset.mem_biUnion.mpr ⟨U,hU,Finset.mem_filter.mpr ⟨hx,hu⟩⟩
  calc
    _ ≤ (A.biUnion t).card := Finset.card_le_card hsub
    _ ≤ ∑ U ∈ A, (t U).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ A, (d+2)^E (FrameChart.format k f) := Finset.sum_le_sum (fun U _ => hx U)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right ((d+2)^E (FrameChart.format k f)) hA

end
end SharpLN.LN.CellZeros
