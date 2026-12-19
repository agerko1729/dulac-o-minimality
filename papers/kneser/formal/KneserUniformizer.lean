import KneserDevelopment
import KneserInverse

/-! # Existence and uniqueness up to real translation of the uniformizer -/

noncomputable section
open Set Complex Function
namespace Short.Kneser.History
set_option autoImplicit false

variable {L : ℂ} {F ψ χ : ℂ → ℂ}

lemma cells_eq {φ : ℂ → ℂ} (e : EqOn ψ φ (region L)) : cells L ψ = cells L φ := by
  ext w
  constructor
  · rintro ⟨z,hz,k,h⟩
    exact ⟨z,hz,k,by rwa [← e hz]⟩
  · rintro ⟨z,hz,k,h⟩
    exact ⟨z,hz,k,by rwa [e hz]⟩

namespace Source
variable (h : Source L F)
include h

lemma uniformization (hc : Linearizes L χ) (hb : Branch L χ ψ) :
    IsOpen (cells L ψ) ∧ (∃ ρ, Uniformizer L ψ ρ) ∧
      ∀ ρ, Uniformizer L ψ ρ → ∃ d : ℝ, ∀ z ∈ region L, ρ (ψ z) = F z + d := by
  have eq := hb.unique h.pt (chart_branch h.pt hc)
  let B := h.transfer
  let G := invFunOn B upper
  have b : BijOn B upper (cells L ψ) := by rw [cells_eq eq]; exact h.bijective
  obtain ⟨ho,han,hbi⟩ := inverse_data open_upper h.analytic b
  have hB (z) (hz : z ∈ upper) : G (B z) = z := b.injOn.leftInvOn_invFunOn hz
  have hG (z) (hz : z ∈ cells L ψ) : B (G z) = z := b.surjOn.rightInvOn_invFunOn hz
  have he (z) (hz : z ∈ upper) : B (z+1) = B z + L := h.shift hz
  have hu : Uniformizer L ψ G := by
    refine ⟨han,hbi,?_⟩
    intro w hw
    obtain ⟨z,hz,rfl⟩ := b.surjOn hw
    rw [← he z hz,hB z hz,hB (z+1) (upper_add hz 1)]
  refine ⟨ho,⟨G,hu⟩,?_⟩
  intro ρ hρ
  let σ := invFunOn ρ (cells L ψ)
  obtain ⟨_,hσ,bσ⟩ := inverse_data ho hρ.analytic hρ.bijective
  have hf : AnalyticOnNhd ℂ (ρ ∘ B) upper := fun z hz =>
    (hρ.analytic _ (b.mapsTo hz)).comp (h.analytic z hz)
  have hg : AnalyticOnNhd ℂ (G ∘ σ) upper := fun z hz =>
    (hu.analytic _ (bσ.mapsTo hz)).comp (hσ z hz)
  have hs (z) (hz : z ∈ upper) : (ρ ∘ B) (z+1) = (ρ ∘ B) z + 1 := by
    simp only [comp_apply,he z hz,hρ.shift _ (b.mapsTo hz)]
  have hl (z) (hz : z ∈ upper) : (G ∘ σ) ((ρ ∘ B) z) = z := by
    have ee : σ (ρ (B z)) = B z := hρ.bijective.injOn.leftInvOn_invFunOn (b.mapsTo hz)
    simp only [comp_apply,ee,hB z hz]
  have hr (z) (hz : z ∈ upper) : (ρ ∘ B) ((G ∘ σ) z) = z := by
    have ee : ρ (σ z) = z := hρ.bijective.surjOn.rightInvOn_invFunOn hz
    have hh : B (G (σ z)) = σ z := hG _ (bσ.mapsTo hz)
    simp only [comp_apply,hh,ee]
  obtain ⟨d,hd⟩ := History.rigid hf (hρ.bijective.mapsTo.comp b.mapsTo) hs hg
    (hu.bijective.mapsTo.comp bσ.mapsTo) hl hr
  refine ⟨d,fun z hz => ?_⟩
  have hh : B (F z) = ψ z := by simpa [B,eq hz] using h.apply_region hz 0
  exact hh ▸ hd (F z) ((h.side z hz.1).mpr hz.2)

end Source
end Short.Kneser.History
