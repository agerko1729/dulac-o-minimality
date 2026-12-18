import Short.TilingMin
import Short.TilingDisk

/-! If the imaginary parts of a sequence of holomorphic functions are
locally bounded below asymptotically by l, and approach l at one moving
point, all differences between moving points vanish on the connected set. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Short.Kneser

theorem sector_flat {S : Set ℂ} (hs : IsPreconnected S)
    (f : ℕ → ℂ → ℂ) (l : ℝ)
    (hreg : ∀ w ∈ S, ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) (ball w r) ∧
        ∀ z ∈ ball w r, l - ε ≤ (f n z).im)
    (a : ℕ → ℂ) {u : ℂ} (hu : u ∈ S) (ha : Tendsto a atTop (𝓝 u))
    (hi : Tendsto (fun n => (f n (a n)).im) atTop (𝓝 l))
    (b : ℕ → ℂ) {v : ℂ} (hv : v ∈ S) (hb : Tendsto b atTop (𝓝 v)) :
    Tendsto (fun n => f n (b n) - f n (a n)) atTop (𝓝 0) := by
  let Q := fun c : ℕ → ℂ => Tendsto (fun n => f n (c n) - f n (a n)) atTop (𝓝 0)
  let P := {w : ℂ | Q (fun _ => w)}
  have here (w : ℂ) (hw : w ∈ S) :
      ∃ U ∈ 𝓝 w, ∀ c d : ℕ → ℂ, (∀ᶠ n in atTop, c n ∈ U) →
        (∀ᶠ n in atTop, d n ∈ U) → Q c → Q d := by
    obtain ⟨r,hr,hd⟩ := hreg w hw
    refine ⟨ball w (r/8), ball_mem_nhds w (by linarith), ?_⟩
    intro c d hc hd' hq
    have hc' : Tendsto (fun n => (f n (c n)).im) atTop (𝓝 l) := by
      have ht := ((Complex.continuous_im.tendsto 0).comp hq).add hi
      simpa only [Function.comp_apply, Complex.sub_im, Complex.zero_im, sub_add_cancel, zero_add] using ht
    have ht := (localized_flat hr hd hc hd' hc').add hq
    change Tendsto (fun n => f n (d n) - f n (a n)) atTop (𝓝 0)
    simpa only [sub_add_sub_cancel, add_zero] using ht
  have cover : S ⊆ interior P ∪ interior Pᶜ := by
    intro w hw
    obtain ⟨U,hU,h⟩ := here w hw
    have hmem : ∀ᶠ _ : ℕ in atTop, w ∈ U := Eventually.of_forall fun _ => mem_of_mem_nhds hU
    by_cases hp : w ∈ P
    · left
      apply mem_interior_iff_mem_nhds.mpr
      refine mem_of_superset hU ?_
      intro z hz
      exact h _ _ hmem (Eventually.of_forall fun _ => hz) hp
    · right
      apply mem_interior_iff_mem_nhds.mpr
      refine mem_of_superset hU ?_
      intro z hz he
      exact hp (h _ _ (Eventually.of_forall fun _ => hz) hmem he)
  have hp : u ∈ P := by
    obtain ⟨U,hU,h⟩ := here u hu
    refine h a _ (ha.eventually hU) (Eventually.of_forall fun _ => mem_of_mem_nhds hU) ?_
    simp [Q]
  have hvp : v ∈ P := by
    by_contra hc
    have hu' := (cover hu).resolve_right (fun hn => interior_subset hn hp)
    have hv' := (cover hv).resolve_left (fun hn => hc (interior_subset hn))
    obtain ⟨_,_,hq,hn⟩ := hs _ _ isOpen_interior isOpen_interior cover ⟨u,hu,hu'⟩ ⟨v,hv,hv'⟩
    exact interior_subset hn (interior_subset hq)
  obtain ⟨U,hU,h⟩ := here v hv
  exact h _ b (Eventually.of_forall fun _ => mem_of_mem_nhds hU) (hb.eventually hU) hvp

end Short.Kneser
