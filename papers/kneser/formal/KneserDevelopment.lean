import KneserCells
import Short.KneserTransition

/-!
# Conformal comparison of the two developments

Transfer a point via the unique half-open representative for the geometric
tiling. Compatibility across the exponential seam makes this an analytic
bijection onto the union of the translated nonreal cells.
-/

noncomputable section
open Set Complex Filter Function
open scoped Topology
namespace Short.Kneser.History
set_option autoImplicit false

variable {F : ℂ → ℂ} {L z : ℂ}

structure Source (L : ℂ) (F : ℂ → ℂ) : Prop where
  pt : IsUpperFixed L
  tiling : Tiling L.re F
  side : ∀ z ∈ initialRegion L, F z ∈ upper ↔ z ∈ upper

namespace Source
variable (h : Source L F)

def transfer (w : ℂ) :=
  let p := h.tiling.toEquiv.symm w
  chart L p.1 + p.2 * L

lemma apply_tile (hz : z ∈ tile L.re) (k : ℤ) :
    h.transfer (F z + k) = chart L z + k * L := by
  let p : tile L.re × ℤ := (⟨z,hz⟩,k)
  change h.transfer (h.tiling.toEquiv p) = _
  unfold transfer
  rw [Equiv.symm_apply_apply]

lemma apply_region (hz : z ∈ region L) (k : ℤ) :
    h.transfer (F z + k) = chart L z + k * L := by
  rcases h.pt.split_region hz.1 with ht | ⟨ht,he⟩
  · exact h.apply_tile ht k
  have hu : log z ∈ domain L := ⟨ht,log_upper hz.2⟩
  have e := h.apply_tile ht (k+1)
  have he' := (h.tiling.seam _ ht he).self_of_nhds
  have hc := edge h.pt hu he
  rw [exp_log (upper_ne hz.2)] at he' hc
  rw [he',hc]
  rw [Int.cast_add,Int.cast_one] at e
  convert e using 1 <;> ring_nf

include h in
lemma representation (hz : z ∈ upper) : ∃ w ∈ domain L, ∃ k : ℤ, z = F w + k := by
  obtain ⟨⟨⟨w,hw⟩,k⟩,he⟩ := h.tiling.bijective.2 z
  change F w + k = z at he
  have hf : F w ∈ upper := by simpa [upper,← he] using hz
  exact ⟨w,⟨hw,(h.side w (h.pt.tile_subset hw)).mp hf⟩,k,he.symm⟩

lemma shift (hz : z ∈ upper) : h.transfer (z+1) = h.transfer z + L := by
  obtain ⟨w,hw,k,rfl⟩ := h.representation hz
  rw [show F w + k + 1 = F w + ↑(k+1) by push_cast; ring,h.apply_tile hw.1,h.apply_tile hw.1]
  push_cast
  ring

lemma bijective : BijOn h.transfer upper (cells L (chart L)) := by
  refine ⟨?_,?_,?_⟩
  · intro u hu
    obtain ⟨w,hw,k,rfl⟩ := h.representation hu
    exact ⟨w,subregion h.pt hw,k,(h.apply_tile hw.1 k).symm⟩
  · intro u hu v hv he
    obtain ⟨w,hw,k,rfl⟩ := h.representation hu
    obtain ⟨z,hz,j,rfl⟩ := h.representation hv
    rw [h.apply_tile hw.1,h.apply_tile hz.1] at he
    obtain ⟨rfl,rfl⟩ := chart_injective h.pt hw hz he
    rfl
  · rintro _ ⟨w,hw,k,rfl⟩
    have hf : F w ∈ upper := (h.side w hw.1).mpr hw.2
    exact ⟨F w + k,by simpa [upper] using hf,h.apply_region hw k⟩

lemma near (hz : z ∈ domain L) (k : ℤ) :
    ∀ᶠ w in 𝓝 z, h.transfer (F w + k) = chart L w + k*L := by
  have hc : ∀ᶠ w in 𝓝 z, w.re < L.re → chart L (exp w) = chart L w + L := by
    rcases eq_or_lt_of_le hz.1.1 with he | hlt
    · exact (edge_germ h.pt hz he.symm).mono (fun _ hw _ => hw)
    filter_upwards [continuousAt_const.eventually_lt continuous_re.continuousAt hlt] with w hw he
    exact (hw.not_ge he.le).elim
  filter_upwards [h.tiling.near h.pt.re hz.1,hc] with w hw he
  rcases lt_or_ge w.re L.re with hl | hr
  · have hh := h.apply_tile (hw.2 hl).1 (k-1)
    rw [(hw.2 hl).2,he hl,Int.cast_sub,Int.cast_one] at hh
    convert hh using 1 <;> ring_nf
  exact h.apply_tile ⟨hr,hw.1⟩ k

lemma analytic : AnalyticOnNhd ℂ h.transfer upper := by
  apply DifferentiableOn.analyticOnNhd _ open_upper
  intro y hy
  obtain ⟨z,hz,k,rfl⟩ := h.representation hy
  let f := fun w => F w + (k:ℂ)
  let g := fun w => chart L w + k*L
  have hf : HasStrictDerivAt f (deriv F z) z := (h.tiling.analytic _ hz.1).hasStrictDerivAt.add_const _
  have hn := h.tiling.deriv_ne_zero h.pt.re hz.1
  let u := hf.localInverse _ _ _ hn
  have he : u (f z) = z := (hf.eventually_left_inverse hn).self_of_nhds
  have hu : DifferentiableAt ℂ u (f z) := (hf.to_localInverse hn).hasDerivAt.differentiableAt
  have ht : Tendsto u (𝓝 (f z)) (𝓝 z) := by simpa only [he] using hu.continuousAt.tendsto
  have hg : DifferentiableAt ℂ g (u (f z)) := by
    rw [he]
    exact ((chart_branch h.pt (koenigs_linearizes h.pt)).analytic _ (subregion h.pt hz)).differentiableAt.add_const _
  have hh : h.transfer =ᶠ[𝓝 (f z)] g ∘ u := by
    filter_upwards [hf.eventually_right_inverse hn,ht.eventually (h.near hz k)] with w hw he
    change h.transfer (f (u w)) = g (u w) at he
    rwa [hw] at he
  exact ((hg.comp (f z) hu).congr_of_eventuallyEq hh).differentiableWithinAt

end Source
end Short.Kneser.History
