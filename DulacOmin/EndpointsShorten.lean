module

public import DulacOmin.EndpointsWindow

@[expose] public section

/-!
# Shortening a first passage by fixed amounts of physical time

Translate the inlet forward and the outlet backward. Uniqueness gives
injectivity of the time translation. An earlier hit of the translated
outlet would yield an earlier hit of the original outlet.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16.Interior.Bridge
namespace DulacOmin.Transport

structure Arc (X : Plane → Plane) (x y : Plane) (t : ℝ) (γ : ℝ → Plane) : Prop where
  pos : 0 < t
  start : γ 0 = x
  finish : γ t = y
  run : ∀ s ∈ Icc 0 t, SolutionAt X γ s

variable {T : Set Atom} {X : Plane → Plane} {U V : Set Plane} {γ η : ℝ → Plane}
  {p q x y z : Plane} {a b t s : ℝ}

theorem Arc.compact (h : Arc X x y t γ) : IsCompact (γ '' Icc 0 t) :=
  isCompact_Icc.image_of_continuousOn fun _ ht => (h.run _ ht).1.continuousAt.continuousWithinAt

theorem Arc.agree (h : Arc X x y t γ) (g : Arc X x z s η)
    {u : ℝ} (hu : 0 ≤ u) (ht : u ≤ t) (hs : u ≤ s) : γ u = η u :=
  GermFlow.Solution.unique (fun _ hx => (h.run _ (Icc_subset_Icc_right ht hx)).lift)
    (fun _ hx => (g.run _ (Icc_subset_Icc_right hs hx)).lift) (h.start.trans g.start.symm)
    (right_mem_Icc.mpr hu)

theorem Arc.reverse (h : Arc X x y t γ) : Arc (-X) y x t (fun s => γ (t-s)) := by
  refine ⟨h.pos,by simp [h.finish],by simp [h.start],fun s hs => ?_⟩
  obtain ⟨he,ha⟩ := h.run (t-s) ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  exact ⟨by simpa [Function.comp_def] using he.scomp s ((hasDerivAt_id' s).const_sub t),ha.neg⟩

theorem Arc.forward (h : Arc (-X) x y t γ) : Arc X y x t (fun s => γ (t-s)) := by
  simpa only [neg_neg] using h.reverse

theorem Arc.cut (h : Arc X x y t γ) (ha : 0 ≤ a) (hb : 0 < b) (ht : a+b ≤ t) :
    Arc X (γ a) (γ (a+b)) b (fun s => γ (s+a)) := by
  refine ⟨hb,by simp,by simp [add_comm],fun s hs => ?_⟩
  obtain ⟨he,ha⟩ := h.run (s+a) ⟨add_nonneg hs.1 ha,by linarith [hs.2]⟩
  exact ⟨he.comp_add_const s a,ha⟩

theorem Arc.endpoint (h : Arc X x y t γ) (g : Arc X x z t η) : y = z :=
  h.finish.symm.trans ((h.agree g h.pos.le le_rfl le_rfl).trans g.finish)

theorem firstHit_unique (ha : AnalyticOnNhd ℝ X U)
    (h : (x,y) ∈ firstHit X U V) (g : (x,z) ∈ firstHit X U V) : y = z := by
  obtain ⟨hy,t,γ,ht,h₀,h₁,hγ,hn⟩ := h
  obtain ⟨hz,s,η,hs,g₀,g₁,hη,gn⟩ := g
  have h : Arc X x y t γ := ⟨ht,h₀,h₁,fun _ hv => ⟨(hγ _ hv).1,ha _ (hγ _ hv).2⟩⟩
  have g : Arc X x z s η := ⟨hs,g₀,g₁,fun _ hv => ⟨(hη _ hv).1,ha _ (hη _ hv).2⟩⟩
  rcases lt_trichotomy t s with hl | rfl | hl
  · exact (gn t ⟨ht,hl⟩ (((h.agree g ht.le le_rfl hl.le).symm.trans h.finish).symm ▸ hy)).elim
  · exact h.endpoint g
  exact (hn s ⟨hs,hl⟩ (((g.agree h hs.le le_rfl hl.le).symm.trans g.finish).symm ▸ hz)).elim

def Window.advance (A : Window T X p a) (x : Plane) : Plane := A.flow (x,a)

theorem Window.arc (A : Window T X p a) (ha : 0 < a) (hx : x ∈ A.U) :
    Arc X x (A.advance x) a (fun s => A.flow (x,s)) :=
  ⟨ha,A.start _ hx,rfl,fun _ hs => A.run _ hx _ (Icc_subset_Icc_right A.more.le hs)⟩

theorem Window.advance_inj (A : Window T X p a) (ha : 0 < a) : InjOn A.advance A.U := by
  intro x hx y hy he
  have h := (A.arc ha hx).reverse
  rw [he] at h
  exact h.endpoint (A.arc ha hy).reverse

theorem Window.advance_analytic (A : Window T X p a) (ha : 0 ≤ a) (hx : x ∈ A.U) :
    AnalyticAt ℝ A.advance x :=
  (A.analytic (x,a) ⟨hx,ha,A.more.le⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

theorem Window.near_arc (A : Window T X p a) (h : Arc X p q a γ)
    (ho : IsOpen U) (hm : γ '' Icc 0 a ⊆ U) :
    ∀ᶠ x in 𝓝 p, ∀ s ∈ Icc 0 a, A.flow (x,s) ∈ U := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s hs
  have he : A.flow (p,s) = γ s := (A.arc h.pos A.base).agree h hs.1 hs.2 hs.2
  exact (A.analytic _ ⟨A.base,hs.1,hs.2.trans A.more.le⟩).continuousAt
    (ho.mem_nhds (he.symm ▸ hm (mem_image_of_mem _ hs)))

theorem Arc.long (h : Arc X x y t γ) (A : Window T X p a) (B : Window T (-X) q b)
    (ha : 0 < a) (hb : 0 < b) (hx : x ∈ A.U) (hy : y ∈ B.U)
    (hu : ∀ s ∈ Icc 0 a, A.flow (x,s) ∈ U) (hv : ∀ s ∈ Icc 0 b, B.flow (y,s) ∈ V)
    (hd : Disjoint U V) : a+b < t := by
  by_contra! hl
  let w := min a t
  have h₀ : 0 ≤ w := le_min ha.le h.pos.le
  have h₁ : w ≤ a := min_le_left _ _
  have h₂ : w ≤ t := min_le_right _ _
  have h₃ : t - w ≤ b := sub_le_iff_le_add'.mpr (by
    rcases le_total a t with hh | hh <;> simp [w,hh] <;> linarith)
  have he : γ w = A.flow (x,w) := h.agree (A.arc ha hx) h₀ h₂ h₁
  have he' : γ w = B.flow (y,t-w) := by
    simpa only [sub_sub_cancel] using
      h.reverse.agree (B.arc hb hy) (sub_nonneg.mpr h₂) (sub_le_self _ h₀) h₃
  exact Set.disjoint_left.mp hd (he.symm ▸ hu _ ⟨h₀,h₁⟩) (he'.symm ▸ hv _ ⟨sub_nonneg.mpr h₂,h₃⟩)

theorem Arc.shorten (h : Arc X x y t γ) (B : Window T (-X) q b) (ha : 0 ≤ a) (hb : 0 < b)
    (ht : a+b < t) (hy : y ∈ V) (hv : V ⊆ B.U)
    (hU : MapsTo γ (Icc a (t-b)) U) (hV : ∀ u ∈ Ioo 0 t, γ u ∉ V) :
    (γ a,B.advance y) ∈ firstHit X U (B.advance '' V) := by
  have hy' : γ (t-b) = B.advance y := h.reverse.agree (B.arc hb (hv hy)) hb.le (by linarith) le_rfl
  have hpos : 0 < t-b-a := by linarith
  refine ⟨mem_image_of_mem _ hy,t-b-a,fun s => γ (s+a),hpos,by simp,by simpa,?_,?_⟩
  · intro u hu
    have hm : u+a ∈ Icc a (t-b) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
    exact ⟨(h.run _ ⟨ha.trans hm.1,hm.2.trans (sub_le_self _ hb.le)⟩).1.comp_add_const u a,hU hm⟩
  rintro u hu ⟨w,hw,he⟩
  have hh := h.cut (a := u+a) (by linarith [hu.1]) hb (by linarith [hu.2])
  change B.advance w = γ (u+a) at he
  rw [← he] at hh
  have he' := hh.endpoint (B.arc hb (hv hw)).forward
  exact hV _ ⟨by linarith [hu.1],by linarith [hu.2]⟩ (he'.symm ▸ hw)

end DulacOmin.Transport
