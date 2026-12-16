module

public import DulacOmin.EndpointsHolonomy

@[expose] public section

/-!
# Genuine first hits along an analytic trajectory

When the reference solution has not visited the outlet point before,
shrinking the section arcs makes the nearby holonomy the actual first
hit. All competing durations are allowed. The compactness argument
with rescaled elapsed time follows Alex Gerko's
[`Travels.eventually_subset`](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Dulac/Dynamics/Passage.lean).
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16.Interior.Bridge
namespace DulacOmin.Transport

variable {T : Set Atom} {X : Plane → Plane} {U : Set Plane} {i j : ℝ → Plane} {r t s : ℝ}

theorem Window.end_eq {b x y p} (A : Window T X p b) (hx : x ∈ A.U) (h : AtTime X x y t)
    (ht : t ≤ A.b) : A.flow (x,t) = y := by
  obtain ⟨h,γ,rfl,rfl,hd⟩ := h
  exact (A.agree hx hd ht (right_mem_Icc.mpr h.le)).symm

private theorem detection (B : Holonomy X i j r t s) (A : Window T X (i r) t)
    (hi : ContinuousAt i r) (hj : ContinuousAt j s) (ht : 0 < t) (ho : IsOpen U)
    (hm : ∀ a ∈ Icc 0 t, A.flow (i r,a) ∈ U)
    (hn : ∀ a ∈ Ico 0 t, A.flow (i r,a) ≠ j s) :
    ∀ᶠ w in 𝓝 (r,s), ∀ a ∈ Icc 0 (B.branch w.1).1, A.flow (i w.1,a) ∈ U ∧
      (AtTime X (i w.1) (j w.2) a → A.flow (i w.1,a) = j w.2 → B.branch w.1 = (a,w.2)) := by
  let τ := fun p : Plane × ℝ => p.2 * (B.branch p.1.1).1
  have hc (b) : ContinuousAt τ ((r,s),b) :=
    continuousAt_snd.mul (B.analytic.continuousAt.fst.comp_of_eq continuousAt_fst.fst rfl)
  have he (b) : τ ((r,s),b) = b*t := by simp [τ,B.base]
  have h : ∀ᶠ w in 𝓝 (r,s), ∀ b ∈ Icc (0:ℝ) 1, A.flow (i w.1,τ (w,b)) ∈ U ∧
      (AtTime X (i w.1) (j w.2) (τ (w,b)) → A.flow (i w.1,τ (w,b)) = j w.2 →
        B.branch w.1 = (τ (w,b),w.2)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro b hb
    have hbt : b*t ∈ Icc 0 t := ⟨mul_nonneg hb.1 ht.le,mul_le_of_le_one_left ht.le hb.2⟩
    let f := fun p : Plane × ℝ => A.flow (i p.1.1,τ p)
    have hf : ContinuousAt f ((r,s),b) :=
      (A.analytic (i r,b*t) ⟨A.base,hbt.1,hbt.2.trans A.more.le⟩).continuousAt.comp_of_eq
        ((hi.comp_of_eq continuousAt_fst.fst rfl).prodMk (hc b)) (by simp [he])
    have hval : f ((r,s),b) = A.flow (i r,b*t) := by simp [f,he]
    have hu : ∀ᶠ p in 𝓝 ((r,s),b), f p ∈ U :=
      hf (ho.mem_nhds (hval.symm ▸ hm _ hbt))
    rcases hb.2.eq_or_lt with rfl | hl
    · let k := fun p : Plane × ℝ => (p.1.1,τ p,p.1.2)
      have hk : ContinuousAt k ((r,s),1) :=
        continuousAt_fst.fst.prodMk ((hc 1).prodMk continuousAt_fst.snd)
      have h₁ : k ((r,s),1) = (r,t,s) := by simp [k,he]
      filter_upwards [hu,hk.tendsto.eventually (h₁.symm ▸ B.unique)] with p hp hq
      exact ⟨hp,fun h _ => hq h⟩
    let g := fun p : Plane × ℝ => j p.1.2
    have hg : ContinuousAt g ((r,s),b) := hj.comp_of_eq continuousAt_fst.snd rfl
    have hv : f ((r,s),b) ≠ g ((r,s),b) := by
      rw [hval]
      exact hn _ ⟨hbt.1,mul_lt_of_lt_one_left ht hl⟩
    filter_upwards [hu,(hf.sub hg).eventually_ne (sub_ne_zero.mpr hv)] with p hp hq
    exact ⟨hp,fun _ he => (hq (sub_eq_zero.mpr he)).elim⟩
  have hp : ∀ᶠ w in 𝓝 (r,s), 0 < (B.branch w.1).1 :=
    (show Tendsto Prod.fst (𝓝 (r,s)) (𝓝 r) from continuousAt_fst.tendsto).eventually
      (B.passage.mono fun _ h => h.1)
  filter_upwards [h,hp] with w hw hp a ha
  have hb : a / (B.branch w.1).1 ∈ Icc 0 1 := ⟨div_nonneg ha.1 hp.le,(div_le_one hp).mpr ha.2⟩
  simpa only [τ,div_mul_cancel₀ _ hp.ne'] using hw _ hb

theorem Holonomy.first_graph (B : Holonomy X i j r t s) (hi : ContinuousAt i r) (hj : ContinuousAt j s)
    {γ : ℝ → Plane} (ht : 0 < t) (h₀ : γ 0 = i r)
    (hγ : ∀ a ∈ Icc 0 t, HasDerivAt γ (X (γ a)) a ∧ γ a ∈ U)
    (hn : ∀ a ∈ Ico 0 t, γ a ≠ j s) (ho : IsOpen U) (ha : AnalyticOnNhd ℝ X U)
    {I' J' : Set ℝ} (hI' : I' ∈ 𝓝 r) (hJ' : J' ∈ 𝓝 s) :
    ∃ I J, IsOpen I ∧ r ∈ I ∧ I ⊆ I' ∧ IsOpen J ∧ s ∈ J ∧ J ⊆ J' ∧
      Definable T J ∧ DefMap T I B.coord ∧ sectionGraph X U I J i j = graphOn I B.coord := by
  have hd (a) (h : a ∈ Icc 0 t) : SolutionAt X γ a := ⟨(hγ _ h).1, ha _ (hγ _ h).2⟩
  obtain ⟨A⟩ := h₀ ▸ analytic_window (T := T) ht.le hd
  have hr (a) (h : a ∈ Icc 0 t) : A.flow (i r,a) = γ a := by
    have he := A.agree (h₀.symm ▸ A.base) hd A.more.le h
    rwa [h₀,eq_comm] at he
  obtain ⟨P,hP,Q,hQ,hpq⟩ := mem_nhds_prod_iff.mp
    (detection B A hi hj ht ho (fun a h => (hr _ h).symm ▸ (hγ _ h).2)
      (fun a h => (hr _ (Ico_subset_Icc_self h)).symm ▸ hn _ h))
  obtain ⟨J,hjo,hjs,hjd,_,hjsub⟩ := small_open (T := T) (Filter.inter_mem hJ' hQ)
  obtain ⟨V,hvo,hvr,hvd,hrun⟩ := B.definable (T := T)
  have hnear : ∀ᶠ u in 𝓝 r, u ∈ I' ∧ u ∈ P ∧ u ∈ V ∧ i u ∈ A.U ∧
      (B.branch u).1 ≤ A.b ∧ B.coord u ∈ J := by
    have h₁ : Iio A.b ×ˢ J ∈ 𝓝 (B.branch r) := by
      rw [B.base]
      exact prod_mem_nhds (Iio_mem_nhds A.more) (hjo.mem_nhds hjs)
    filter_upwards [hI',hP,hvo.mem_nhds hvr,hi (A.isOpen.mem_nhds A.base),
      B.analytic.continuousAt h₁] with _ h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁,h₂,h₃,h₄,h₅.1.le,h₅.2⟩
  obtain ⟨I,hio,hir,hid,_,hisub⟩ := small_open (T := T) hnear
  have hu := subset_closure.trans hisub
  have hv := subset_closure.trans hjsub
  refine ⟨I,J,hio,hir,fun _ h => (hu h).1,hjo,hjs,fun _ h => (hv h).1,hjd,
    hvd.restrict hid (fun _ h => (hu h).2.2.1),?_⟩
  ext ⟨u,v⟩
  change ((u ∈ I ∧ v ∈ J) ∧ (i u,j v) ∈ firstHit X U (j '' J)) ↔ u ∈ I ∧ B.coord u = v
  by_cases hu' : u ∈ I
  swap
  · simp [hu']
  obtain ⟨_,hp,hv',hx,hb,hy⟩ := hu hu'
  let b := (B.branch u).1
  have htime : AtTime X (i u) (j (B.coord u)) b := hrun _ hv'
  have hpos : 0 < b := htime.1
  have hlast := A.end_eq hx htime hb
  have hsafe (v) (h : v ∈ J) := hpq (show (u,v) ∈ P ×ˢ Q from ⟨hp,(hv h).2⟩)
  have huniq {a v} (h : v ∈ J) (ht : AtTime X (i u) (j v) a) (hle : a ≤ b) :
      B.branch u = (a,v) :=
    (hsafe v h _ ⟨ht.1.le,hle⟩).2 ht (A.end_eq hx ht (hle.trans hb))
  constructor
  · rintro ⟨⟨_,hv⟩,_,a,δ,ha',h₀,h₁,hs,hn⟩
    change δ 0 = i u at h₀
    have hd (z) (h : z ∈ Icc 0 a) : SolutionAt X δ z := ⟨(hs _ h).1,ha _ (hs _ h).2⟩
    rcases le_or_gt a b with h | h
    · exact ⟨hu',congrArg Prod.snd (huniq hv ⟨ha',δ,h₀,h₁,hd⟩ h)⟩
    have he := A.agree (h₀.symm ▸ hx) (fun _ h' => hd _ (Icc_subset_Icc_right h.le h')) hb
      (right_mem_Icc.mpr hpos.le)
    rw [h₀,hlast] at he
    exact (hn _ ⟨hpos,h⟩ ⟨B.coord u,hy,he.symm⟩).elim
  rintro ⟨_,rfl⟩
  let δ := fun a => A.flow (i u,a)
  have hd (a) (h : a ∈ Icc 0 b) : SolutionAt X δ a := A.run _ hx _ ⟨h.1,h.2.trans hb⟩
  refine ⟨⟨hu',hy⟩,mem_image_of_mem _ hy,b,δ,hpos,A.start _ hx,hlast,
    fun a h => ⟨(hd _ h).1,(hsafe _ hy _ h).1⟩,?_⟩
  rintro a ha ⟨w,hw,he⟩
  have h' : AtTime X (i u) (j w) a := ⟨ha.1,δ,A.start _ hx,he.symm,
    fun _ h => hd _ (Icc_subset_Icc_right ha.2.le h)⟩
  exact ha.2.ne' (congrArg Prod.fst (huniq hw h' ha.2.le))

end DulacOmin.Transport
