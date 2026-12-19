import KneserRealSides
import KneserContinuation

/-! # Kneser's domain as the interior of the union with the real sides -/

noncomputable section
open Set Complex Filter
open scoped Topology
namespace Short.Kneser.History
set_option autoImplicit false

variable {L : ℂ} {F χ ψ : ℂ → ℂ} {τ : ℝ → ℂ}

theorem Source.interior (h : Source L F) (hc : Linearizes L χ) (hb : Branch L χ ψ) :
    (∃ τ, RealSides L ψ τ) ∧
    ∀ τ, RealSides L ψ τ → interior (fullCells L ψ τ) = cells L ψ := by
  classical
  have eq := hb.unique h.pt (chart_branch h.pt hc)
  have hl (x : ℝ) (hx : x ∈ Icc L.re (Real.exp L.re)) (hne : x ≠ 1) :
      ∃ f : ℂ → ℂ, AnalyticAt ℂ f x ∧ f x ∈ row L ∧ ψ =ᶠ[𝓝[region L] (x:ℂ)] f := by
    obtain ⟨f,hf,hr,he⟩ := extend_chart h.pt hx hne
    refine ⟨f,hf,hr,?_⟩
    filter_upwards [eventually_mem_nhdsWithin,he.filter_mono (nhdsWithin_mono _ inter_subset_right)]
      with w hw he
    exact (eq hw).trans he
  constructor
  · have H (x : ℝ) : ∃ w : ℂ, x ∈ Icc L.re (Real.exp L.re) → x ≠ 1 →
        ∃ f : ℂ → ℂ, AnalyticAt ℂ f x ∧ f x = w ∧ ψ =ᶠ[𝓝[region L] (x:ℂ)] f := by
      by_cases hh : x ∈ Icc L.re (Real.exp L.re) ∧ x ≠ 1
      · obtain ⟨f,hf,_,he⟩ := hl x hh.1 hh.2
        exact ⟨f x,fun _ _ => ⟨f,hf,rfl,he⟩⟩
      exact ⟨0,fun h₁ h₂ => (hh ⟨h₁,h₂⟩).elim⟩
    choose τ hτ using H
    exact ⟨τ,hτ⟩
  intro τ hτ
  have hrow (x : ℝ) (hx : x ∈ Icc L.re (Real.exp L.re)) (hne : x ≠ 1) : τ x ∈ row L := by
    obtain ⟨f,hf,hr,he⟩ := hl x hx hne
    obtain ⟨g,hg,hv,he'⟩ := hτ x hx hne
    let _ := mem_closure_iff_nhdsWithin_neBot.mp (h.axis_closure hx)
    have ht := (hf.continuousAt.continuousWithinAt (s := region L)).tendsto.congr' he.symm
    have ht' := (hg.continuousAt.continuousWithinAt (s := region L)).tendsto.congr' he'.symm
    rwa [← hv,← tendsto_nhds_unique ht ht']
  have hs : fullCells L ψ τ ⊆ cells L ψ ∪ row L := by
    rintro u (hu | ⟨x,hx,hne,k,rfl⟩)
    · exact .inl hu
    obtain ⟨w,hw,j,he⟩ := hrow x hx hne
    exact .inr ⟨w,hw,j+k,by rw [← he]; push_cast; ring⟩
  apply Subset.antisymm
  · intro u hu
    rcases hs (interior_subset hu) with hh | hh
    · exact hh
    have hi := interior_mono hs hu
    rw [cells_eq eq] at hi
    exact (row_not_interior h.pt hh hi).elim
  exact interior_maximal subset_union_left (h.uniformization hc hb).1

end Short.Kneser.History
