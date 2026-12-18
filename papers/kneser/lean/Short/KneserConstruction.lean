import Short.UnconditionalStatement
import Short.SeamFixed
import Short.SeamSymmetry
import Short.ConeTransform
import Short.UnivalenceDivergence
import Short.Univalence

/-! Existence of the Kneser map by a contractive integral equation
along the straight edge of the initial region. -/
noncomputable section
open Complex Filter Set
open scoped Topology

namespace Short.Kneser
open Seam

theorem holomorphic_map {L : ℂ} (pt : IsUpperFixed L) : ∃ F, RegionData L F := by
  obtain ⟨g,hg,he,hp,hq⟩ := exists_density pt
  obtain ⟨f,F,hf,hp',han,hseam,hr,hi⟩ := exists_extension pt hg he hp hq
  let c := I * f L / (Real.pi : ℂ)
  have hci : 0 < c.im := by
    simpa [c, div_ofReal_im] using div_pos hp' Real.pi_pos
  have hb : EndBound L F c := by
    intro ε hε
    obtain ⟨C,hC⟩ := transform_end pt hf ε hε
    refine ⟨C,?_⟩
    filter_upwards [hC,self_mem_nhdsWithin] with z hz hzi
    rw [hi hzi]
    exact hz
  have hd := upper_diverges pt han hseam hci hb
  have h₁ : (F 1).im = 0 := by
    have hx : (1:ℝ) ∈ Icc L.re (Real.exp L.re) :=
      ⟨pt.re.lt_one.le, by linarith [Real.add_one_le_exp L.re, pt.re.pos]⟩
    simpa using hr 1 hx
  let G := fun z => F z - F 1
  have hG (z : ℂ) : (G z).im = (F z).im := by simp only [G,sub_im,h₁,sub_zero]
  refine ⟨G,region_of_divergence pt (han.sub analyticOnNhd_const) (sub_self _) ?_ ?_ ?_⟩
  · intro x hx
    rw [hG,hr x hx]
  · intro z ht hz
    dsimp only [G]
    rw [hseam z ht hz]
    ring
  · simpa only [hG] using hd

theorem map_exists : MapExists := by
  obtain ⟨L,hL,_⟩ := exists_unique_upperPoint
  obtain ⟨F,hF⟩ := holomorphic_map hL
  exact ⟨L,F,hF⟩

end Short.Kneser
