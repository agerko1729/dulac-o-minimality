module

public import DulacOmin.ReturnArcs

@[expose] public section

/-!
# Closing a compact portion of a return trajectory

The circle parametrization uses the compact-to-Hausdorff argument of
`Dulac.solution_circle` from Alex Gerko's Dulac library, here applied
to two joined arcs with a common pair of endpoints.
-/

noncomputable section
open Set Function Dulac
open scoped Topology

namespace DulacOmin.Returns

theorem jordan_loop {g : ℝ → Plane} {L : ℝ} (hp : 0 < L)
    (hc : ContinuousOn g (Icc 0 L)) (he : g 0 = g L) (hi : InjOn g (Ico 0 L)) :
    Geometry.Jordan (g '' Icc 0 L) := by
  let _ : Fact (0 < L) := ⟨hp⟩
  let e := AddCircle.equivIco L 0
  let f := AddCircle.liftIco L 0 g
  have hm (u : AddCircle L) : (e u).val ∈ Ico 0 L := by simpa using (e u).property
  have hf (u : AddCircle L) : f u = g (e u).val := rfl
  have hri : range f = g '' Icc 0 L := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨_,Ico_subset_Icc_self (hm u),rfl⟩
    · rintro ⟨t,ht,rfl⟩
      rcases ht.2.lt_or_eq with h | h
      · exact ⟨(t : AddCircle L),AddCircle.liftIco_zero_coe_apply ⟨ht.1,h⟩⟩
      · rw [h,← he]
        exact ⟨((0 : ℝ) : AddCircle L),AddCircle.liftIco_zero_coe_apply ⟨le_rfl,hp⟩⟩
  have hinj : Injective f := by
    intro u v h
    rw [hf, hf] at h
    exact e.injective (Subtype.ext (hi (hm u) (hm v) h))
  let u := Equiv.ofInjective f hinj
  have hu : Continuous u := (AddCircle.liftIco_zero_continuous he hc).subtype_mk _
  rw [← hri]
  exact ⟨(AddCircle.homeomorphCircle hp.ne').symm.trans
    (Continuous.homeoOfEquivCompactToT2 (f := u) hu)⟩

theorem jordan_join {a b : ℝ} (hab : a < b) {g : ℝ → Plane}
    (hc : ContinuousOn g (Icc a b)) (hi : InjOn g (Icc a b))
    {U : Set Plane} (B : Arc U (g b) (g a)) (hdis : Disjoint (g '' Ioo a b) B.trace) :
    Geometry.Jordan (g '' Icc a b ∪ B.trace) := by
  let A : Arc univ (g a) (g b) := Arc.ofInterval hab.le hc hi (fun _ _ => mem_univ _) rfl rfl
  have hlen : A.len = b-a := rfl
  have he (u : ℝ) : A.f u = g (a+u) := rfl
  have htrace : A.trace = g '' Icc a b := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨a+u,⟨by linarith [hu.1],by linarith [hu.2]⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      refine ⟨u-a,⟨sub_nonneg.mpr hu.1,by linarith [hu.2]⟩,?_⟩
      rw [he,add_sub_cancel]
  rw [← htrace,← A.paste_image B]
  apply jordan_loop (by linarith [B.nonneg]) (A.paste_cont B)
  · rw [A.paste_left B A.nonneg, A.paste_right B (le_add_of_nonneg_right B.nonneg),
      add_sub_cancel_left, A.start, B.finish]
  · refine A.paste_inj B Ico_subset_Icc_self ?_
    intro u hu v hv hu' hv' h
    have hbt : v - A.len ∈ Ico 0 B.len := ⟨sub_nonneg.mpr hv',by linarith [hv.2]⟩
    rcases hu.1.eq_or_lt with h0 | hp
    · rw [← h0,A.start] at h
      exact hbt.2.ne (B.inj (Ico_subset_Icc_self hbt) ⟨B.nonneg,le_rfl⟩ (h.symm.trans B.finish.symm))
    · exact disjoint_left.mp hdis
        ⟨a+u,⟨by linarith,by linarith⟩,(he u).symm⟩
        ⟨_,Ico_subset_Icc_self hbt,h.symm⟩

/-- Close the trajectory around any prescribed compact middle subarc,
using a connector which avoids an additional compact obstacle. -/
theorem close_middle {g : ℝ → Plane} {T u v : ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (hi : InjOn g (Icc 0 T))
    (hu : 0 < u) (huv : u ≤ v) (hv : v < T)
    {W H : Set Plane} (hw : IsPreconnected W) (h0 : g 0 ∈ W) (h1 : g T ∈ W)
    (hdis : Disjoint (g '' Ioo 0 T) W) (hh : IsClosed H) (hhw : Disjoint H W) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < u ∧ v < b ∧ b ≤ T ∧ ∃ F : Set Plane,
      IsClosed F ∧ g a ∈ F ∧ g b ∈ F ∧ Disjoint (g '' Ioo a b) F ∧
        Geometry.Jordan (g '' Icc a b ∪ F) ∧ Disjoint H F := by
  let K := g '' Icc u v
  have hk : IsClosed K := (isCompact_Icc.image_of_continuousOn
    (hg.mono (Icc_subset_Icc hu.le hv.le))).isClosed
  have hku : K ⊆ g '' Ioo 0 T := image_mono fun _ hx => ⟨hu.trans_le hx.1,hx.2.trans_lt hv⟩
  have hsub : W ⊆ (K ∪ H)ᶜ := by
    intro x hx hm
    rcases hm with hl | hr
    · exact disjoint_left.mp hdis (hku hl) hx
    · exact disjoint_left.mp hhw hr hx
  obtain ⟨C⟩ := simple_connector (hk.union hh).isOpen_compl hw hsub h0 h1
  let M := Icc 0 T ∩ g ⁻¹' C.trace
  have hm : IsCompact M := isCompact_Icc.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed isClosed_Icc C.compact.isClosed) inter_subset_left
  have hn {w : ℝ} (hw : w ∈ M) (hw' : w ∈ Icc u v) : False :=
    C.within hw.2 (Or.inl ⟨w,hw',rfl⟩)
  have hp : 0 ≤ T := (hu.trans_le huv).le.trans hv.le
  obtain ⟨a,⟨ha,ha'⟩,hmax⟩ := (hm.inter_right isClosed_Iic).exists_isGreatest
    (show (M ∩ Iic u).Nonempty from ⟨0,⟨⟨le_rfl,hp⟩,C.first⟩,hu.le⟩)
  obtain ⟨b,⟨hb,hb'⟩,hmin⟩ := (hm.inter_right isClosed_Ici).exists_isLeast
    (show (M ∩ Ici v).Nonempty from ⟨T,⟨⟨hp,le_rfl⟩,C.last⟩,hv.le⟩)
  have hau : a < u := lt_of_le_of_ne ha' fun he => hn ha ⟨he.ge,he.le.trans huv⟩
  have hvb : v < b := lt_of_le_of_ne hb' fun he => hn hb ⟨huv.trans he.le,he.ge⟩
  have hab : a < b := (hau.trans_le huv).trans hvb
  obtain ⟨B⟩ := C.between hb.2 ha.2
  have hI : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1.1 hb.1.2
  have hF : Disjoint (g '' Ioo a b) B.trace := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨s,hs,rfl⟩ hmem
    have hs' : s ∈ M := ⟨hI (Ioo_subset_Icc_self hs),B.within hmem⟩
    rcases le_or_gt s u with h | h
    · exact hs.1.not_ge (hmax ⟨hs',h⟩)
    rcases le_or_gt v s with h' | h'
    · exact hs.2.not_ge (hmin ⟨hs',h'⟩)
    exact hn hs' ⟨h.le,h'.le⟩
  exact ⟨a,b,ha.1.1,hau,hvb,hb.1.2,B.trace,B.compact.isClosed,B.last,B.first,hF,
    jordan_join hab (hg.mono hI) (hi.mono hI) B hF,
    disjoint_left.mpr fun _ h h' => C.within (B.within h') (Or.inr h)⟩

end DulacOmin.Returns
