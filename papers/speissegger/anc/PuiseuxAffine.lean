module
public import PuiseuxKernel

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {X : Type} {l : Filter X} {x y q : X → ℝ} {b c : ℝ → ℝ} {v : ℝ}

theorem Germ.diff (h : Germ b) : ∀ᶠ t in 𝓝[>] (0:ℝ), DifferentiableAt ℝ b t := by
  obtain ⟨ν,_,B,hB,he⟩ := h
  filter_upwards [(eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_Ioi).mpr he,
    self_mem_nhdsWithin,hB.smooth.1] with t h ht hB
  exact ((H_deriv ht ν).differentiableAt.mul hB).congr_of_eventuallyEq h

def shift (b c : ℝ → ℝ) (r : ℚ) (t : ℝ) := b t + H r t * c t

theorem Germ.shift (hb : Germ b) (hc : Germ c) (r : ℚ) : Germ (Puiseux.shift b c r) :=
  hb.add ((Germ.power r).mul hc)

theorem affine_comp (hx : Tendsto x l (𝓝[>] 0)) (b c : ℝ → ℝ) (r s : ℚ) :
    affine x (affine x y b r) c s =ᶠ[l] affine x y (shift b c r) (r+s) := by
  filter_upwards [hx.eventually self_mem_nhdsWithin] with z hz
  simp only [affine,shift,H_add hz]
  field_simp [H_ne hz]
  ring

theorem drift_comp (hx : Tendsto x l (𝓝[>] 0)) (hb : Germ b) (hc : Germ c) (r s : ℚ) :
    drift x (affine x y b r) (drift x y q b r) c s =ᶠ[l]
      drift x y q (shift b c r) (r+s) := by
  filter_upwards [hx.eventually self_mem_nhdsWithin,hx.eventually hb.diff,hx.eventually hc.diff]
    with z hz hb hc
  change 0 < x z at hz
  have he : deriv (shift b c r) (x z) =
      deriv b (x z) + ((r:ℝ)*H r (x z)/x z*c (x z) + H r (x z)*deriv c (x z)) :=
    (hb.hasDerivAt.add ((H_deriv hz r).mul hc.hasDerivAt)).deriv
  simp only [drift,affine,euler,he,shift,H_add hz,Rat.cast_add]
  field_simp [H_ne hz]
  ring

theorem Comparable.change (h : Comparable l x y) (hx : Tendsto x l (𝓝[>] 0))
    (hb : Germ b) (r : ℚ) : Comparable l x (affine x y b r) := by
  intro c hc
  obtain ⟨s,w,hw,ht⟩ := h _ (hb.shift hc r)
  have he := affine_comp (y := y) hx b c r (s-r)
  rw [add_sub_cancel] at he
  exact ⟨s-r,w,hw,ht.congr' he.symm⟩

theorem Comparable.pick [NeBot l] (h : Comparable l x y) (hx : Tendsto x l (𝓝[>] 0))
    (hy : Tendsto y l (𝓝 v)) (hb : Conv b v) :
    ∃ (r : ℚ) (w : ℝ), 0 < r ∧ w ≠ 0 ∧ Tendsto (affine x y b r) l (𝓝 w) := by
  obtain ⟨r,w,hw,ht⟩ := h _ hb.germ
  refine ⟨r,w,?_,hw,ht⟩
  by_contra! hn
  have hp := (Conv.const 1).scale (neg_nonneg.mpr hn)
  have he := (hy.sub (hb.limit.comp hx)).mul (hp.limit.comp hx)
  rw [sub_self,zero_mul] at he
  have hz : Tendsto (affine x y b r) l (𝓝 0) := by
    apply he.congr'
    filter_upwards [hx.eventually self_mem_nhdsWithin] with z hz
    simp [affine,H_neg hz,div_eq_mul_inv]
  exact hw (tendsto_nhds_unique ht hz)

theorem Regular.lift (hx : Tendsto x l (𝓝[>] 0)) (hb : Germ b) {r : ℚ}
    (h : Regular l x (affine x y b r) (drift x y q b r)) : Regular l x y q := by
  obtain ⟨c,s,w,hc,hw,h⟩ := h
  have he := affine_comp (y := y) hx b c r s
  have hd := drift_comp (y := y) (q := q) hx hb hc r s
  refine ⟨shift b c r,r+s,w,hb.shift hc r,hw.congr' he,?_⟩
  rcases h with h | ⟨ν,f,⟨t,ht,F,hF,hi,h⟩,hf⟩
  · left
    filter_upwards [h,hd] with z e i
    exact i.symm.trans e
  right
  refine ⟨ν,f,⟨t,ht,F,hF,hi,?_⟩,hf⟩
  filter_upwards [h,he,hd] with z h e i
  simpa only [e,i] using h

theorem back (hx : Tendsto x l (𝓝[>] 0)) (hb : Conv b v) {r : ℚ} (hr : 0 < r)
    (w : ℝ) : Kernel l x (affine x y b r) w y (fun _ => v) := by
  have h := (hb.kernel (w := affine x y b r) (v := w) hx).add
    (((Conv.power hr).kernel hx).mul Kernel.state hx) hx
  simp only [zero_mul,add_zero] at h
  apply h.congr
  filter_upwards [hx.eventually self_mem_nhdsWithin] with z hz
  rw [affine,mul_div_cancel₀ _ (H_ne hz _),add_sub_cancel]

end Speissegger.Puiseux
