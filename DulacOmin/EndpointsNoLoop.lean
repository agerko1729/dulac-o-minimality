module

public import DulacOmin.EndpointsSplit

@[expose] public section

/-!
# No positive-time return to a regular point near an elementary saddle

This permits the first outlet hit to be expressed using the ordered orbit
relation. Without a no-return hypothesis, a later hit on a periodic orbit
could masquerade as an intermediate hit.
-/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface

namespace DulacOmin.Transport

variable {X Y : Plane → Plane} {U V : Set Plane} {p q : Plane}

def NoLoop (X : Plane → Plane) := ∃ U ∈ 𝓝 (0:Plane), ∀ p, Runs X U p p → p = 0

theorem runs_mono (h : Runs X U p q) (hs : U ⊆ V) : Runs X V p q := by
  obtain ⟨t,γ,ht,h₀,h₁,hd⟩ := h
  exact ⟨t,γ,ht,h₀,h₁,fun s h => ⟨(hd s h).1, hs (hd s h).2⟩⟩

private theorem scalar_loop {f x : ℝ → ℝ} (hf : ∀ y, AnalyticAt ℝ f y)
    (hz : ∀ y, f y = 0 ↔ y = 0) {t : ℝ} (ht : 0 < t) (he : x 0 = x t)
    (hd : ∀ u ∈ Icc 0 t, HasDerivAt x (f (x u)) u) : ∀ u ∈ Icc 0 t, x u = 0 := by
  obtain ⟨u, hu, hf'⟩ := exists_hasDerivAt_eq_zero ht
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt) he
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  exact zeros hf ((hz 0).mpr rfl) (Ioo_subset_Icc_self hu) ((hz _).mp hf') hd

theorem noLoop_of_axis {f : ℝ → ℝ} (hf : ∀ x, AnalyticAt ℝ f x)
    (hz : ∀ x, f x = 0 ↔ x = 0) {l : ℝ} (hl : l ≠ 0)
    (he : ∀ p, (X p).1 = f p.1) (hv : ∀ z, (X (0,z)).2 = l*z) : NoLoop X := by
  refine ⟨univ, univ_mem, ?_⟩
  rintro p ⟨t,γ,ht,h₀,h₁,hd⟩
  have hc := h₀.trans h₁.symm
  have hx := scalar_loop (x := fun s => (γ s).1) hf hz ht (congrArg Prod.fst hc)
    (fun s hs => by simpa [he] using (hd s hs).1.hasFDerivAt.fst.hasDerivAt)
  have hy := scalar_loop (x := fun s => (γ s).2) (f := fun x => l*x)
    (fun _ => analyticAt_const.mul analyticAt_id) (fun _ => by simp [hl])
    ht (congrArg Prod.snd hc) (fun s hs => by
      have h : γ s = (0,(γ s).2) := Prod.ext (hx _ hs) rfl
      have hh := (hd s hs).1
      rw [h] at hh
      simpa [hv] using hh.hasFDerivAt.snd.hasDerivAt)
  rw [← h₀]
  exact Prod.ext (hx 0 (left_mem_Icc.mpr ht.le)) (hy 0 (left_mem_Icc.mpr ht.le))

theorem NoLoop.unit {u : Plane → ℝ} (h : NoLoop Y) (hu : AnalyticAt ℝ u 0)
    (hp : u 0 ≠ 0) (he : ∀ᶠ x in 𝓝 0, X x = u x • Y x) : NoLoop X := by
  have pos {u : Plane → ℝ} {Z : Plane → Plane} (h : NoLoop Z) (hu : AnalyticAt ℝ u 0)
      (hp : 0 < u 0) (he : ∀ᶠ x in 𝓝 0, X x = u x • Z x) : NoLoop X := by
    obtain ⟨U, hU, hUV⟩ := h
    have hi := continuousAt_const.eventually_lt hu.continuousAt hp
    let V := U ∩ {x | X x = u x • Z x ∧ AnalyticAt ℝ u x ∧ 0 < u x}
    refine ⟨V, Filter.inter_mem hU (he.and (hu.eventually_analyticAt.and hi)), fun p hr => ?_⟩
    have hc : ContinuousOn u V := fun _ hx => hx.2.2.1.continuousAt.continuousWithinAt
    have hz := (runs_rescale hc (fun _ hx => hx.2.2.2) (fun _ hx => hx.2.1)).mp hr
    exact hUV p (runs_mono hz inter_subset_left)
  rcases lt_or_gt_of_ne hp with hn | hn
  · obtain ⟨U, hU, hN⟩ := h
    have h' : NoLoop (-Y) := ⟨U, hU, fun p hr => hN p (by simpa using run_neg hr)⟩
    exact pos h' hu.neg (neg_pos.mpr hn) (he.mono fun _ hx => by simpa)
  exact pos h hu hn he

theorem NoLoop.pullback (C : Saddle.Change) (h : NoLoop (C.push X)) : NoLoop X := by
  obtain ⟨U, hU, hN⟩ := h
  let V := C.f ⁻¹' U ∩ {x | C.g (C.f x) = x ∧ AnalyticAt ℝ C.f x}
  have hv : V ∈ 𝓝 (0:Plane) :=
    Filter.inter_mem (C.tendsto hU) (C.left.and C.analytic.eventually_analyticAt)
  refine ⟨V, hv, fun p hr => ?_⟩
  have hz : C.f p = 0 := hN _ (run_map
    (fun x (hx : x ∈ V) => hx.2.2.differentiableAt) (fun _ hx => hx.1)
    (fun x hx => by simp only [Saddle.Change.push, hx.2.1]) hr)
  rw [← hr.start.2.1, hz, C.zero_inv]

theorem saddle_noLoop {a b : ℝ} (hX : Saddle.Diagonal X a b) : NoLoop X := by
  obtain ⟨C, u, g, hu, ha, _, he⟩ := hX.prepare
  let Y := fun p : Plane => (p.1, -(b/a)*p.2*(1+p.1*p.2*g p))
  have hY : NoLoop Y := noLoop_of_axis (f := id) (fun _ => analyticAt_id)
    (fun _ => Iff.rfl) (neg_ne_zero.mpr (div_pos hX.bpos hX.apos).ne')
    (fun _ => rfl) (fun _ => by simp [Y])
  exact NoLoop.pullback C (hY.unit hu (ha.trans_ne hX.apos.ne') (he.mono fun _ hx => hx.2))

theorem node_noLoop {l : ℝ} (hX : SaddleNode.Semi X l) : NoLoop X := by
  obtain ⟨C, k, u, P, B, _, hu, h₀, _, hne, _, he⟩ := hX.prepared
  let Y := fun p : Plane => (p.1^(k+1), P.eval p.1*p.2 + p.1^(k+1)*B p)
  have hY : NoLoop Y := noLoop_of_axis (f := fun x => x^(k+1))
    (fun _ => analyticAt_id.fun_pow _) (fun _ => by simp) hne
    (fun _ => rfl) (fun _ => by simp [Y])
  exact NoLoop.pullback C (hY.unit hu h₀ he)

end DulacOmin.Transport
