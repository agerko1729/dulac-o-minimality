import Short.KneserClassical
import Short.TilingLocal
import Short.KneserGraph

/-! A bijective half-open development extends univalently across the
right edge, so yields the closed initial-region formulation. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Short.Kneser
variable {L : ℂ} {F : ℂ → ℂ}

theorem IsUpperFixed.split_region (h : IsUpperFixed L) {z : ℂ} (hz : z ∈ initialRegion L) :
    z ∈ tile L.re ∨ Complex.log z ∈ tile L.re ∧ (Complex.log z).re = L.re := by
  rcases lt_or_eq_of_le hz.2.1 with hl | he
  · exact .inl ⟨hz.1,hl.trans_eq h.radius⟩
  · exact .inr (h.log_edge hz he)

theorem Tiling.analytic_region (H : Tiling L.re F) (h : IsUpperFixed L) :
    AnalyticOnNhd ℂ F (initialRegion L) := by
  intro z hz
  rcases h.split_region hz with hl | ⟨ht,he⟩
  · exact H.analytic _ hl
  · have hs : z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (.inl (h.re.pos.trans_le hz.1))
    have hlog : AnalyticAt ℂ Complex.log z := analyticAt_id.clog hs
    have ha : AnalyticAt ℂ (fun w => F (Complex.log w) + 1) z :=
      ((H.analytic _ ht).comp hlog).add analyticAt_const
    apply ha.congr
    filter_upwards [hlog.continuousAt.eventually (H.seam _ ht he),
      eventually_ne_nhds (h.ne_zero_mem hz)] with w hw hn
    rw [Complex.exp_log hn] at hw
    exact hw.symm

theorem Tiling.inj_region (H : Tiling L.re F) (h : IsUpperFixed L) :
    InjOn F (initialRegion L) := by
  have repr (z : ℂ) (hz : z ∈ initialRegion L) : ∃ w ∈ tile L.re, ∃ k : ℤ,
      F z = F w + k ∧ z = if k = 0 then w else Complex.exp w := by
    rcases h.split_region hz with hl | ⟨ht,he⟩
    · exact ⟨z,hl,0,by simp,by simp⟩
    · have hr := (H.seam _ ht he).self_of_nhds
      have heq := Complex.exp_log (h.ne_zero_mem hz)
      exact ⟨Complex.log z, ht,1,by simpa [heq] using hr,by simp [heq]⟩
  intro z hz w hw he
  obtain ⟨u,hu,k,hk,hku⟩ := repr z hz
  obtain ⟨v,hv,l,hl,hlv⟩ := repr w hw
  obtain ⟨rfl,rfl⟩ := H.shift_inj hu hv k l (hk.symm.trans (he.trans hl))
  exact hku.trans hlv.symm

theorem Spec.initial {A : ℝ → ℝ} (h : Spec A) : InitialData A := by
  have ha := (spec_iff A).mp h
  obtain ⟨a,F,hf,hT,hr⟩ := ha.complex
  let L := upperPoint a
  have hL : IsUpperFixed L := hf.upper
  have H : Tiling L.re F := hT
  exact ⟨ha.analytic,ha.normalized,ha.abel,L,F,hL.fixed,hL.pos,hL.lt_pi,
    H.analytic_region hL,H.inj_region hL,hr⟩

end Short.Kneser
