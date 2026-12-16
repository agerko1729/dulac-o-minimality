module

public import DulacOmin.EndpointsCompact
public import DulacOmin.EndpointsTransport
public import DulacOmin.FamiliesDefinable
public import DulacOmin.Vendor.Dulac.Saddle.Normalization
public import DulacOmin.Vendor.Dulac.SaddleNode.Preparation

@[expose] public section

/-! # Pulling a passage relation back through local analytic coordinates -/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface Hilbert16.Interior.Bridge

namespace DulacOmin.Transport

variable {X Y : Plane → Plane} {U V : Set Plane} {p q : Plane} {T : Set Atom}

/-- Arbitrarily small definable open neighborhoods with definable positive-time
passage relation. -/
def Local (T : Set Atom) (X : Plane → Plane) : Prop :=
  ∀ W ∈ 𝓝 (0 : Plane), ∃ U, IsOpen U ∧ 0 ∈ U ∧ U ⊆ W ∧ Definable T U ∧
    Definable T (runSet X U)

theorem run_map {g : Plane → Plane} (hg : ∀ x ∈ U, DifferentiableAt ℝ g x)
    (hm : MapsTo g U V) (he : ∀ x ∈ U, fderiv ℝ g x (X x) = Y (g x))
    (hr : Runs X U p q) : Runs Y V (g p) (g q) := by
  obtain ⟨t, γ, ht, h₀, h₁, hd⟩ := hr
  refine ⟨t, g ∘ γ, ht, congrArg g h₀, congrArg g h₁, fun s hs => ?_⟩
  obtain ⟨hd, hx⟩ := hd s hs
  exact ⟨((hg _ hx).hasFDerivAt.comp_hasDerivAt s hd).congr_deriv (he _ hx), hm hx⟩

theorem map_runSet {g f : Plane → Plane}
    (hg : DefMap T U g) (hr : Definable T (runSet X U))
    (hgd : ∀ x ∈ U, DifferentiableAt ℝ g x) (hfd : ∀ y ∈ V, DifferentiableAt ℝ f y)
    (hgm : MapsTo g U V) (hfm : MapsTo f V U)
    (he : ∀ y ∈ V, g (f y) = y)
    (hx : ∀ x ∈ U, fderiv ℝ g x (X x) = Y (g x))
    (hy : ∀ y ∈ V, fderiv ℝ f y (Y y) = X (f y)) : Definable T (runSet Y V) := by
  have hs : runSet X U ⊆ U ×ˢ U := fun _ h => ⟨Runs.start h, Runs.stop h⟩
  let G := fun w : Plane × Plane => (g w.1, g w.2)
  have hh : runSet Y V = G '' runSet X U := by
    ext w
    constructor
    · intro h
      exact ⟨(f w.1, f w.2), run_map hfd hfm hy h,
        Prod.ext (he _ (Runs.start h)) (he _ (Runs.stop h))⟩
    rintro ⟨v, hv, rfl⟩
    exact run_map hgd hgm hx hv
  rw [hh]
  exact ((hg.prod hg).restrict hr hs).image

theorem rescale_set {u : Plane → ℝ} (hu : ContinuousOn u U) (hp : ∀ x ∈ U, 0 < u x)
    (he : ∀ x ∈ U, X x = u x • Y x) : runSet X U = runSet Y U :=
  Set.ext fun _ => runs_rescale hu hp he

theorem run_neg (h : Runs X U p q) : Runs (-X) U q p := by
  obtain ⟨t, γ, ht, h₀, h₁, hd⟩ := h
  refine ⟨t, fun s => γ (t-s), ht, by simpa, by simpa, fun s hs => ?_⟩
  obtain ⟨he, hm⟩ := hd (t-s) ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  exact ⟨by simpa [Function.comp_def] using he.scomp s ((hasDerivAt_id' s).const_sub t), hm⟩

theorem neg_set (h : Definable T (runSet X U)) : Definable T (runSet (-X) U) := by
  let L := (ContinuousLinearMap.snd ℝ Plane Plane).prod (ContinuousLinearMap.fst ℝ Plane Plane)
  have he : runSet (-X) U = L ⁻¹' runSet X U := by
    ext w
    change Runs (-X) U w.1 w.2 ↔ Runs X U w.2 w.1
    exact ⟨fun hh => by simpa using run_neg hh, run_neg⟩
  rw [he]
  exact h.pull L

theorem Local.unit {u : Plane → ℝ} (h : Local T Y) (hu : AnalyticAt ℝ u 0) (hp : u 0 ≠ 0)
    (he : ∀ᶠ x in 𝓝 0, X x = u x • Y x) : Local T X := by
  intro W hW
  have hreg := hu.eventually_analyticAt
  rcases lt_or_gt_of_ne hp with hn | hn
  · have hv := hu.continuousAt.eventually_lt continuousAt_const hn
    obtain ⟨U, ho, hz, hs, hd, hr⟩ := h _ (Filter.inter_mem hW (he.and (hreg.and hv)))
    refine ⟨U, ho, hz, fun _ hx => (hs hx).1, hd, ?_⟩
    have h₁ : ContinuousOn (-u) U := fun _ hx => (hs hx).2.2.1.neg.continuousAt.continuousWithinAt
    have h₂ : ∀ x ∈ U, X x = (-u) x • (-Y) x := fun _ hx => by simpa using (hs hx).2.1
    rw [rescale_set h₁ (fun _ hx => neg_pos.mpr (hs hx).2.2.2) h₂]
    exact neg_set hr
  have hv := continuousAt_const.eventually_lt hu.continuousAt hn
  obtain ⟨U, ho, hz, hs, hd, hr⟩ := h _ (Filter.inter_mem hW (he.and (hreg.and hv)))
  refine ⟨U, ho, hz, fun _ hx => (hs hx).1, hd, ?_⟩
  have h₁ : ContinuousOn u U := fun _ hx => (hs hx).2.2.1.continuousAt.continuousWithinAt
  rw [rescale_set h₁ (fun _ hx => (hs hx).2.2.2) (fun _ hx => (hs hx).2.1)]
  exact hr

theorem Local.pullback (C : Saddle.Change) (h : Local T (C.push X)) : Local T X := by
  intro W hW
  obtain ⟨V, hv, ho, hz⟩ := mem_nhds_iff.mp (Filter.inter_mem hW
    (C.left.and C.analytic.eventually_analyticAt))
  obtain ⟨W', hw, hs, ha, hg⟩ := compact_analytic_graph (T := T) (isCompact_singleton (x := (0:Plane)))
    (show AnalyticOnNhd ℝ C.g {0} from fun _ he => by rw [mem_singleton_iff.mp he]; exact C.analytic_inv)
  have hnear := (C.tendsto_inv (ho.mem_nhds hz))
  obtain ⟨U, hu, h₀, hsub, hd, hr⟩ :=
    h _ (Filter.inter_mem (hw.mem_nhds (hs (mem_singleton _))) (Filter.inter_mem hnear C.right))
  have hmap : DefMap T U C.g := DefMap.restrict hg hd (fun _ hx => (hsub hx).1)
  let N := C.g '' U
  have hN : N ⊆ V := by rintro _ ⟨x, hx, rfl⟩; exact (hsub hx).2.1
  have hgm : MapsTo C.g U N := fun _ hx => mem_image_of_mem _ hx
  have hfm : MapsTo C.f N U := by rintro _ ⟨x, hx, rfl⟩; rwa [(hsub hx).2.2]
  have hl : ∀ x ∈ V, C.g (C.f x) = x := fun _ hx => (hv hx).2.1
  have hfd : ∀ x ∈ V, DifferentiableAt ℝ C.f x := fun _ hx => (hv hx).2.2.differentiableAt
  have hgd : ∀ x ∈ U, DifferentiableAt ℝ C.g x := fun x hx => (ha x (hsub hx).1).differentiableAt
  have hn : IsOpen N := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [ho.mem_nhds (hN hx), (hfd _ (hN hx)).continuousAt (hu.mem_nhds (hfm hx))]
      with y hy hy'
    exact ⟨C.f y, hy', hl y hy⟩
  refine ⟨N, hn, ⟨0, h₀, C.zero_inv⟩, fun _ hx => (hv (hN hx)).1, hmap.image,
    map_runSet hmap hr hgd (fun _ hx => hfd _ (hN hx)) hgm hfm (fun _ hx => hl _ (hN hx)) ?_ ?_⟩
  · intro x hx
    have hV := hN (hgm hx)
    have he : C.g ∘ C.f =ᶠ[𝓝 (C.g x)] id := (ho.eventually_mem hV).mono fun y hy => hl y hy
    have hgf : DifferentiableAt ℝ C.g (C.f (C.g x)) := by rw [(hsub hx).2.2]; exact hgd _ hx
    have hc := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ hgf (hfd _ hV), (hsub hx).2.2, fderiv_id] at hc
    exact congrArg (fun L : Plane →L[ℝ] Plane => L (X (C.g x))) hc
  intro y hy
  simp only [Saddle.Change.push, hl y (hN hy)]

end DulacOmin.Transport
