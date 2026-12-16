module

public import DulacOmin.EndpointsWindow
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section

/-!
# Local first hits at regular analytic points

A small fixed positive time moves the reference point. By continuity
it moves every point of a sufficiently small neighborhood outside that
neighborhood. Thus a trajectory contained there must have short duration.
-/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface Hilbert16.Interior.Bridge
namespace DulacOmin.Transport

variable {T : Set Atom} {X : Plane → Plane} {p : Plane} {W : Set Plane}

theorem window_at_point (ha : AnalyticAt ℝ X p) : Nonempty (Window T X p 0) := by
  let γ := fun t : ℝ => p+t • X p
  have h : γ 0 = p := by simp [γ]
  rw [← h]
  apply analytic_window le_rfl
  intro t ht
  have ht' := le_antisymm ht.2 ht.1
  subst t
  rw [SolutionAt,h]
  exact ⟨(((hasDerivAt_id' 0).smul_const (X p)).const_add p).congr_deriv (one_smul _ _),ha⟩

theorem Window.escapes_before (A : Window T X p 0) (hn : X p ≠ 0) {d : ℝ} (hd' : 0 < d) :
    ∃ t ∈ Ioo 0 (min A.b d), ∃ U ∈ 𝓝 p, ∀ x ∈ U, A.flow (x,t) ∉ U := by
  have hd := (A.run _ A.base _ (left_mem_Icc.mpr A.more.le)).1
  simp only [A.start _ A.base] at hd
  have hv : ∀ᶠ t in 𝓝[>] (0 : ℝ), A.flow (p,t) ≠ p :=
    (hd.eventually_ne hn).filter_mono (nhdsWithin_mono _ fun _ ht => ne_of_gt ht)
  have hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (min A.b d) := Ioo_mem_nhdsGT (lt_min A.more hd')
  obtain ⟨t,ht,he⟩ := (hi.and hv).exists
  obtain ⟨U,V,ho,ho',hp,hp',hdj⟩ := t2_separation he.symm
  let f := fun x => A.flow (x,t)
  have hc : ContinuousAt f p := (A.analytic (p,t) ⟨A.base,ht.1.le,ht.2.le.trans (min_le_left _ _)⟩).continuousAt.comp_of_eq
    (continuousAt_id.prodMk continuousAt_const) rfl
  exact ⟨t,ht,U ∩ f ⁻¹' V,Filter.inter_mem (ho.mem_nhds hp) (hc (ho'.mem_nhds hp')),
    fun _ hx hy => Set.disjoint_left.mp hdj hy.1 hx.2⟩

theorem Window.escapes (A : Window T X p 0) (hn : X p ≠ 0) :
    ∃ t ∈ Ioo 0 A.b, ∃ U ∈ 𝓝 p, ∀ x ∈ U, A.flow (x,t) ∉ U := by
  simpa only [min_self] using A.escapes_before hn A.more

theorem regular_firstHit (ha : AnalyticAt ℝ X p) (hn : X p ≠ 0) (hw : W ∈ 𝓝 p) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧ Definable T U ∧
      ∀ D ⊆ U, Definable T D → Definable T (runSet X D) ∧
        ∀ B, Definable T B → Definable T (firstHit X D B) := by
  obtain ⟨A⟩ := window_at_point (T := T) ha
  obtain ⟨v,hv,V,hV,he⟩ := A.escapes hn
  obtain ⟨U,ho,hp,hd,_,hs⟩ := small_open (T := T) (Filter.inter_mem hw
    (Filter.inter_mem (A.isOpen.mem_nhds A.base) (Filter.inter_mem hV ha.eventually_analyticAt)))
  have hsub := subset_closure.trans hs
  refine ⟨U,ho,hp,fun _ hx => (hsub hx).1,hd,fun D hD hd' => ?_⟩
  have hU : D ⊆ A.U := fun _ hx => (hsub (hD hx)).2.1
  have hDV : D ⊆ V := fun _ hx => (hsub (hD hx)).2.2.1
  have hA : AnalyticOnNhd ℝ X D := fun _ hx => (hsub (hD hx)).2.2.2
  have htimed {γ : ℝ → Plane} {t : ℝ} (ht : 0 < t)
      (h : ∀ s ∈ Icc 0 t, HasDerivAt γ (X (γ s)) s ∧ γ s ∈ D) {B : Set Plane}
      (hB : ∀ s ∈ Ioo 0 t, γ s ∈ B) : ((γ 0,γ t),t) ∈ A.timed D B := by
    have h₀ := (h _ (left_mem_Icc.mpr ht.le)).2
    have hd (s) (hs : s ∈ Icc 0 t) : SolutionAt X γ s := ⟨(h s hs).1,hA _ (h s hs).2⟩
    have hshort : t < v := by
      by_contra! hv'
      have hγ := A.agree (hU h₀) (fun _ hs => hd _ (Icc_subset_Icc_right hv' hs)) hv.2.le
      exact he _ (hDV h₀) (hγ (right_mem_Icc.mpr hv.1.le) ▸ hDV (h _ ⟨hv.1.le,hv'⟩).2)
    exact ⟨hU h₀,ht,(hshort.trans hv.2).le,γ,rfl,rfl,fun _ hs => ⟨hd _ hs,(h _ hs).2⟩,hB⟩
  constructor
  · have he' : runSet X D = {w | ∃ t, (w,t) ∈ A.timed D D} := by
      ext ⟨x,y⟩
      constructor
      · rintro ⟨t,γ,h,rfl,rfl,hd⟩
        exact ⟨t,htimed h hd (fun _ hs => (hd _ (Ioo_subset_Icc_self hs)).2)⟩
      rintro ⟨t,_,ht,_,γ,h₀,h₁,h,_⟩
      exact ⟨t,γ,ht,h₀,h₁,fun _ hs => ⟨(h _ hs).1.1,(h _ hs).2⟩⟩
    rw [he']
    exact (A.timed_definable hd' hd').ex
  intro B hB
  have he' : firstHit X D B = {w | w.2 ∈ B ∧ ∃ t, (w,t) ∈ A.timed D Bᶜ} := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨hy,t,γ,ht,rfl,rfl,hd,hb⟩
      exact ⟨hy,t,htimed ht hd hb⟩
    rintro ⟨hy,t,_,ht,_,γ,h₀,h₁,h,hb⟩
    exact ⟨hy,t,γ,ht,h₀,h₁,fun _ hs => ⟨(h _ hs).1.1,(h _ hs).2⟩,hb⟩
  rw [he']
  exact (hB.pull (ContinuousLinearMap.snd ℝ Plane Plane)).inter (A.timed_definable hd' hB.compl).ex

end DulacOmin.Transport
