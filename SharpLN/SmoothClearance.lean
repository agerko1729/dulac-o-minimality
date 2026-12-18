module

public import SharpLN.SmoothSemialgebraic

@[expose] public section

/-!
# Compact portions of sign conditions

Each nonzero test is separated from zero by a positive
clearance. On a bounded set some strictly positive
clearance is feasible and the greatest feasible clearance
up to one is attained.
-/

namespace SharpLN.SmoothSA

open Set Function Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {X ι : Type} [TopologicalSpace X] [Fintype ι] (f : ι → X → ℝ) (S : Set X)

def Determines := ∀ x y, (∀ i, (0 < f i x ↔ 0 < f i y) ∧ (f i x = 0 ↔ f i y = 0)) →
  (x ∈ S ↔ y ∈ S)

def Clear (δ : ℝ) (x : X) := ∀ i, f i x = 0 ∨ δ ≤ |f i x|

omit [TopologicalSpace X] [Fintype ι] in
theorem Clear.mono {x : X} {t u : ℝ} (h : Clear f u x) (ht : t ≤ u) : Clear f t x :=
  fun i => (h i).imp_right (le_trans ht)

omit [TopologicalSpace X] in
theorem exists_clear (x : X) : ∃ δ ∈ Ioc (0 : ℝ) 1, Clear f δ x := by
  classical
  let s := insert 1 ((Finset.univ.image (fun i => |f i x|)).erase 0)
  have hn : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ := s.min' hn
  have hδ : 0 < δ := by
    unfold δ
    rcases Finset.mem_insert.mp (Finset.min'_mem s hn) with he | he
    · exact he.symm ▸ zero_lt_one
    · obtain ⟨h,h'⟩ := Finset.mem_erase.mp he
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h'
      exact lt_of_le_of_ne (hi ▸ abs_nonneg _) (Ne.symm h)
  refine ⟨δ,⟨hδ,Finset.min'_le _ _ (Finset.mem_insert_self _ _)⟩,fun i => ?_⟩
  by_cases h : f i x = 0
  · exact .inl h
  · exact .inr (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨abs_ne_zero.mpr h,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)))

omit [Fintype ι] in
theorem clear_closed (hc : ∀ i, Continuous (f i)) :
    IsClosed {p : ℝ × X | Clear f p.1 p.2} := by
  unfold Clear
  rw [ofPred_forall]
  exact isClosed_iInter fun i => (isClosed_eq ((hc i).comp continuous_snd) continuous_const).union
    (isClosed_le continuous_fst ((hc i).comp continuous_snd).abs)

theorem clip_closed (hc : ∀ i, Continuous (f i)) (hs : Determines f S) {δ : ℝ} (hδ : 0 < δ) :
    IsClosed {x | x ∈ S ∧ Clear f δ x} := by
  let A := {x | x ∈ S ∧ Clear f δ x}
  refine isClosed_of_closure_subset fun x hx => ?_
  have hC : IsClosed {x | Clear f δ x} :=
    (clear_closed f hc).preimage (continuous_const.prodMk continuous_id)
  have hcl : Clear f δ x := closure_minimal (show A ⊆ {x | Clear f δ x} from fun _ h => h.2) hC hx
  have he (i : ι) : ∀ᶠ y in 𝓝 x, y ∈ A → (0 < f i x ↔ 0 < f i y) ∧ (f i x = 0 ↔ f i y = 0) := by
    rcases lt_trichotomy (f i x) 0 with h | h | h
    · filter_upwards [((hc i).tendsto x).eventually (gt_mem_nhds h)] with y hy _
      simp [h.not_gt,h.ne,hy.not_gt,hy.ne]
    · have hh : |f i x| < δ := by rwa [h,abs_zero]
      filter_upwards [((hc i).abs.tendsto x).eventually (gt_mem_nhds hh)] with y hy ha
      have h' := (ha.2 i).resolve_right hy.not_ge
      simp [h,h']
    · filter_upwards [((hc i).tendsto x).eventually (lt_mem_nhds h)] with y hy _
      simp [h,h.ne',hy,hy.ne']
  obtain ⟨y,hy,hxy⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually (eventually_all.mpr he)).exists
  exact ⟨(hs x y (fun i => hxy i hy)).mpr hy.1,hcl⟩

theorem maximum_clearance (hc : ∀ i, Continuous (f i)) (hs : Determines f S)
    {K : Set X} (hK : IsCompact K) (hi : S ⊆ K) (hn : S.Nonempty) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, IsCompact {x | x ∈ S ∧ Clear f δ x} ∧ {x | x ∈ S ∧ Clear f δ x}.Nonempty ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y ∈ S, Clear f t y → t ≤ δ := by
  have hk (δ : ℝ) (hδ : 0 < δ) : IsCompact {x | x ∈ S ∧ Clear f δ x} :=
    hK.of_isClosed_subset (clip_closed f S hc hs hδ) (fun _ h => hi h.1)
  obtain ⟨x,hx⟩ := hn
  obtain ⟨u,hu,hu'⟩ := exists_clear f x
  let A := (Icc u 1 ×ˢ {x | x ∈ S ∧ Clear f u x}) ∩ {p | Clear f p.1 p.2}
  have hA : IsCompact A := (isCompact_Icc.prod (hk u hu.1)).inter_right (clear_closed f hc)
  have hn : (u,x) ∈ A := ⟨⟨⟨le_rfl,hu.2⟩,hx,hu'⟩,hu'⟩
  obtain ⟨p,hp,hm⟩ := hA.exists_isMaxOn ⟨_,hn⟩ continuous_fst.continuousOn
  have hpos := hu.1.trans_le hp.1.1.1
  refine ⟨p.1,⟨hpos,hp.1.1.2⟩,hk _ hpos,⟨p.2,hp.1.2.1,hp.2⟩,fun t ht y hy hcl => ?_⟩
  rcases le_total t u with h | h
  · exact h.trans hp.1.1.1
  · exact hm (show (t,y) ∈ A from ⟨⟨⟨h,ht.2⟩,hy,hcl.mono f h⟩,hcl⟩)

end
end SharpLN.SmoothSA
