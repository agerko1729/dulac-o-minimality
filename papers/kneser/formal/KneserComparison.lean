import KneserInterior
import Short.KneserConstruction
import Short.RegionUnique

/-!
# Identification with the geometric Abel coordinate

Use the release construction for the geometric coordinate only. The
logarithmic linearization, branch, translated cells and uniformization
are supplied by the preceding modules.
-/

noncomputable section
open Set Complex Filter
open scoped Topology
namespace Short.Kneser.History
set_option autoImplicit false

lemma source_exists : ∃ (L : ℂ) (F : ℂ → ℂ) (A : ℝ → ℝ),
    RegionData L F ∧ Spec A ∧ (∀ x : ℝ, F x = A x) ∧ Source L F := by
  obtain ⟨M,G,hm,h₀,hπ,han,hi,hn,hr,he⟩ := map_exists
  let p : IsUpperFixed M := ⟨hm,h₀,hπ⟩
  obtain ⟨A,hA,_⟩ := initialData_of_initialRegion p han hi hn hr
    (fun z hz hw => he z hw (hz.2.trans_eq p.radius.symm))
  have hspec := hA.spec
  obtain ⟨ha,h₁,he,L,F,hf,hpos,hlt,hF,hi,hr⟩ := hA
  let pt : IsUpperFixed L := ⟨hf,hpos,hlt⟩
  have hu := isUnivalentAbel_of_initialRegion ha h₁ he pt hF hi hr
  have H := initialMap_of_real pt hF hi hr he
  have hp := H.positive hu hr
  have hs := H.reflection hr
  have ht := H.tiling (upper_end pt hF H.seam hp) hs A hu hr
  have hd : RegionData L F := ⟨hf,hpos,hlt,hF,hi,by simpa [h₁] using hr 1,
    fun x _ => by rw [hr,ofReal_im],
    fun z h hz => (ht.seam z ⟨h.ge,hz.trans_eq pt.radius⟩ h).self_of_nhds⟩
  refine ⟨L,F,A,hd,hspec,hr,pt,ht,fun z hz => ⟨?_,hp z hz⟩⟩
  intro he
  change 0 < (F z).im at he
  rcases lt_trichotomy z.im 0 with h | h | h
  · have hh := hp (star z) (star_mem_initialRegion hz) (neg_pos.mpr h)
    rw [hs z hz] at hh
    exact (not_lt_of_ge he.le (neg_pos.mp hh)).elim
  · rw [show z = (z.re:ℂ) from Complex.ext rfl h,hr,ofReal_im] at he
    exact (lt_irrefl _ he).elim
  · exact h

theorem normalization {A : ℝ → ℝ} (hA : Spec A) (d : ℝ) :
    Tendsto (fun x => A x + d) atBot (𝓝 0) ↔ d = 2 := by
  have h0 : A 0 = -1 := by
    have h := hA.2.2.1 0
    rw [Real.exp_zero,hA.2.1] at h
    linarith
  have ht := (((hA.1 0).continuousAt.tendsto.comp Real.tendsto_exp_atBot).sub_const 1).add_const d
  have h : Tendsto (fun x => A x + d) atBot (𝓝 (-2+d)) := by
    simpa only [Function.comp_apply,hA.2.2.1,add_sub_cancel_right,h0,
      show (-1:ℝ)-1 = -2 by norm_num] using ht
  constructor
  · intro hh
    linarith [tendsto_nhds_unique h hh]
  · rintro rfl
    simpa using h

/-- No premise of Koenigs linearization, branch existence, disjointness
of translated cells or existence of a conformal uniformizer. -/
theorem identification : Identification := by
  obtain ⟨L,F,A,hf,hs,hr,H⟩ := source_exists
  refine ⟨L,F,A,hf,hs,fun x _ => hr x,normalization hs,normalized_inverse hs,
    ⟨_,koenigs_linearizes H.pt⟩,?_⟩
  intro χ hχ
  refine ⟨?_,⟨_,chart_branch H.pt hχ⟩,?_⟩
  · intro z hz
    rw [hχ.unique H.pt hz]
    exact koenigs_limit H.pt hz
  intro ψ hb
  obtain ⟨ho,⟨ρ,hρ⟩,hu⟩ := H.uniformization hχ hb
  obtain ⟨he,hi⟩ := H.interior hχ hb
  refine ⟨ho,he,hi,?_,?_⟩
  · obtain ⟨d,hd⟩ := hu ρ hρ
    let σ := fun w => ρ w + ((2 - d : ℝ) : ℂ)
    have hh (z) (hz : z ∈ region L) : σ (ψ z) = F z + (2 : ℝ) := by
      unfold σ
      rw [hd z hz,ofReal_sub]
      ring
    exact ⟨σ,hρ.translate _,(H.continues hs hr hh _).mpr rfl⟩
  intro σ hσ
  obtain ⟨d,hd⟩ := hu σ hσ
  exact ⟨d,hd,H.continues hs hr hd⟩

end Short.Kneser.History
