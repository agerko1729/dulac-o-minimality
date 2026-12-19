import KneserUpper
import Short.KneserLocal

/-! # Inverting an analytic bijection on an open domain -/

noncomputable section
open Set Complex Filter Function
open scoped Topology
namespace Short.Kneser.History
set_option autoImplicit false

variable {s t : Set ℂ} {f : ℂ → ℂ}

lemma inverse_data (hs : IsOpen s) (hf : AnalyticOnNhd ℂ f s) (hb : BijOn f s t) :
    IsOpen t ∧ AnalyticOnNhd ℂ (invFunOn f s) t ∧ BijOn (invFunOn f s) t s := by
  have h' (z : ℂ) (hz : z ∈ s) : deriv f z ≠ 0 :=
    deriv_ne_zero_of_locally_inj (hf z hz) (hs.mem_nhds hz) hb.injOn
  have ht : IsOpen t := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    obtain ⟨z,hz,rfl⟩ := hb.surjOn hw
    rw [← (hf z hz).hasStrictDerivAt.map_nhds_eq (h' z hz)]
    exact mem_map.mpr (mem_of_superset (hs.mem_nhds hz) hb.mapsTo)
  refine ⟨ht,?_,hb.symm hb.invOn_invFunOn.symm⟩
  apply DifferentiableOn.analyticOnNhd _ ht
  intro w hw
  obtain ⟨z,hz,rfl⟩ := hb.surjOn hw
  have hl : ∀ᶠ w in 𝓝 z, invFunOn f s (f w) = w :=
    (hs.eventually_mem hz).mono (fun _ hw => hb.injOn.leftInvOn_invFunOn hw)
  exact ((hf z hz).hasStrictDerivAt.to_local_left_inverse (h' z hz) hl).hasDerivAt.differentiableAt.differentiableWithinAt

end Short.Kneser.History
