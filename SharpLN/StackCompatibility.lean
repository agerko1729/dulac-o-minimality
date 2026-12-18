module

public import SharpLN.WallBands
public import SharpLN.SharpWalls

@[expose] public section

/-!
# Labeling the whole stack of ordered walls (§9.3)

Include at least one wall, for example height zero. Wall
labels for the input and its two germs then determine even
the two infinite sectors.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n k : ℕ} {B : Set (RealSpace n)} {f : Fin k → RealSpace n → ℝ}
variable {X : Set (RealSpace (n+1))}

private theorem right_germ {A : Set ℝ} {l t : ℝ} (h : l < t)
    (he : Disjoint (Ioc l t) (frontier A)) :
    t ∈ A ↔ ∃ v, l < v ∧ Ioo l v ⊆ A := by
  have hr : relBoundary univ A = frontier A := by
    simp [relBoundary, frontier_eq_closure_inter_closure, compl_eq_univ_sdiff]
  rw [← hr] at he
  rcases constant_label isPreconnected_Ioc (subset_univ _) he with ha | ha
  · exact iff_of_true (ha ⟨h,le_rfl⟩) ⟨t,h,fun _ ht => ha ⟨ht.1,ht.2.le⟩⟩
  · refine iff_of_false (Set.disjoint_left.mp ha ⟨h,le_rfl⟩) ?_
    rintro ⟨v,hv,hs⟩
    obtain ⟨z,hz,hz'⟩ := exists_between (lt_min h hv)
    exact Set.disjoint_left.mp ha ⟨hz,hz'.le.trans (min_le_left _ _)⟩
      (hs ⟨hz,hz'.trans_le (min_le_right _ _)⟩)

private theorem left_germ {A : Set ℝ} {u t : ℝ} (h : t < u)
    (he : Disjoint (Ico t u) (frontier A)) :
    t ∈ A ↔ ∃ v, v < u ∧ Ioo v u ⊆ A := by
  have hr : relBoundary univ A = frontier A := by
    simp [relBoundary, frontier_eq_closure_inter_closure, compl_eq_univ_sdiff]
  rw [← hr] at he
  rcases constant_label isPreconnected_Ico (subset_univ _) he with ha | ha
  · exact iff_of_true (ha ⟨le_rfl,h⟩) ⟨t,h,fun _ ht => ha ⟨ht.1.le,ht.2⟩⟩
  · refine iff_of_false (Set.disjoint_left.mp ha ⟨le_rfl,h⟩) ?_
    rintro ⟨v,hv,hs⟩
    obtain ⟨z,hz,hz'⟩ := exists_between (max_lt h hv)
    exact Set.disjoint_left.mp ha ⟨(le_max_left _ _).trans hz.le,hz'⟩
      (hs ⟨(le_max_right _ _).trans_lt hz,hz'⟩)

theorem stack_compatible (hk : 0 < k) (ho : ∀ x ∈ B, StrictMono (fun i => f i x))
    (hb : onBase B (boundaryHeights X) ⊆ walls B f)
    (hl : ∀ i T, T = X ∨ T = rightLabel X ∨ T = leftLabel X →
      sectionGraph B (f i) ⊆ T ∨ Disjoint (sectionGraph B (f i)) T)
    (i : StackIndex k) : stack B f i ⊆ X ∨ Disjoint (stack B f i) X := by
  rcases i with i | m
  · exact hl i X (.inl rfl)
  have hmiss {x : RealSpace n} {t : ℝ} (hx : x ∈ B) (h : ∀ i, t ≠ f i x) :
      t ∉ frontier (fiber X x) := by
    intro ht
    have hm : Fin.snoc x t ∈ onBase B (boundaryHeights X) := by
      simp [onBase,boundaryHeights,hx,ht]
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hb hm)
    exact h j (by simpa using hj.2)
  have hcompat (j : Fin k) (T : Set (RealSpace (n+1))) (hT : T = rightLabel X ∨ T = leftLabel X)
      (h : ∀ z ∈ sector B f m, z ∈ X ↔ Fin.snoc (Fin.init z) (f j (Fin.init z)) ∈ T) :
      sector B f m ⊆ X ∨ Disjoint (sector B f m) X := by
    have hm (z : RealSpace (n+1)) (hz : z ∈ sector B f m) :
        Fin.snoc (Fin.init z) (f j (Fin.init z)) ∈ sectionGraph B (f j) := by
      simp [sectionGraph,hz.1]
    rcases hl j T (.inr hT) with hh | hh
    · exact .inl fun z hz => (h z hz).mpr (hh (hm z hz))
    · exact .inr (Set.disjoint_left.mpr fun z hz hx =>
        Set.disjoint_left.mp hh (hm z hz) ((h z hz).mp hx))
  by_cases hm : 0 < m.val
  · let j : Fin k := ⟨m.val-1,by omega⟩
    refine hcompat j (rightLabel X) (.inl rfl) ?_
    intro z hz
    obtain ⟨hx,h₁,h₂⟩ := (sector_iff ho m).mp hz
    have ht := h₁ j (by change m.val-1 < m.val; omega)
    have hd : Disjoint (Ioc (f j (Fin.init z)) (z (Fin.last n))) (frontier (fiber X (Fin.init z))) := by
      apply Set.disjoint_left.mpr
      intro t hh
      refine hmiss hx (fun i => ?_)
      rcases le_or_gt i j with hi | hi
      · exact ((ho _ hx).monotone hi |>.trans_lt hh.1).ne'
      · have hv : m.val ≤ i.val := by change m.val-1 < i.val at hi; omega
        exact (hh.2.trans_lt (h₂ i hv)).ne
    simpa only [fiber,rightLabel,mem_ofPred_eq,Fin.snoc_init_self,Fin.init_snoc,Fin.snoc_last]
      using right_germ ht hd
  · let j : Fin k := ⟨0,hk⟩
    refine hcompat j (leftLabel X) (.inr rfl) ?_
    intro z hz
    obtain ⟨hx,_,h₂⟩ := (sector_iff ho m).mp hz
    have ht := h₂ j (by omega)
    have hd : Disjoint (Ico (z (Fin.last n)) (f j (Fin.init z))) (frontier (fiber X (Fin.init z))) := by
      apply Set.disjoint_left.mpr
      intro t hh
      exact hmiss hx fun i => (hh.2.trans_le ((ho _ hx).monotone (show j ≤ i from Nat.zero_le _))).ne
    simpa only [fiber,leftLabel,mem_ofPred_eq,Fin.snoc_init_self,Fin.init_snoc,Fin.snoc_last]
      using left_germ ht hd

end

end SharpLN.Presentation
