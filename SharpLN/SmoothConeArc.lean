module

public import SharpLN.SmoothNearDerivative
public import SharpLN.SmoothConeChoice

@[expose] public section

/-!
# Simultaneous position and tangent estimates in a semialgebraic set

For a prescribed tolerance the chosen arc is differentiable
at all sufficiently small positive parameters. Its tangent
vectors stay within three times the initial tolerance.
-/

namespace SharpLN.SmoothSA

open Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {m : ℕ} {S : Set (Space m)} {x u : Space m} {ε : ℝ} {a : ℕ → ℕ}

theorem cone_arc (ha : SmoothCover a) (hq : QE) (hS : SA (· ∈ S)) (he : 0 < ε)
    (h : ∃ᶠ t in 𝓝[>] (0 : ℝ), ∃ y, NearRay S x u ε t y) :
    ∃ g : ℝ → Space m, ∀ᶠ t in 𝓝[>] (0 : ℝ), NearRay S x u ε t (g t) ∧
      DifferentiableAt ℝ g t ∧ dist (deriv g t) u < 3*ε := by
  obtain ⟨g,T,⟨d,hd⟩,hg,hg'⟩ := ray_choice hq hS he h
  obtain ⟨n,_,c,hc⟩ := ha _ d T hd
  let f : ℝ → Space (m+1) := fun t => Fin.snoc (g t) t
  let i := Fin.last m
  have hf (j) (y) (hy : y ∈ (c j).source) : f (y i) = y := by
    have hh := hg _ (hc.symm ▸ mem_iUnion_of_mem j hy)
    unfold f i
    rw [← hh,Fin.snoc_init_self]
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ j, ∃ y ∈ (c j).source, y i = t := by
    filter_upwards [hg'] with t h'
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hc ▸ h'.1)
    exact ⟨j,_,hj,by simp [i]⟩
  have hD := forward_deriv c i hq hf ht
  have hv (j : Fin m) : ∀ᶠ t in 𝓝[>] (0 : ℝ), |deriv f t j.castSucc - u j| < 3*ε := by
    refine near_deriv c i hq hf ht j.castSucc (z := x j) ?_
    exact hg'.mono fun t hh => by simpa [f] using hh.2.2.2 j
  refine ⟨g,?_⟩
  filter_upwards [hg',hD,eventually_all.mpr hv] with t hy hd' hv'
  have hdf := forward_derivative c i hf hd'
  have hdg : HasDerivAt g (Fin.init (deriv f t)) t := by
    apply hasDerivAt_pi.mpr
    intro j
    have hj := hasDerivAt_pi.mp hdf j.castSucc
    simpa [Fin.init,f] using hj
  refine ⟨hy.2,hdg.differentiableAt,?_⟩
  rw [hdg.deriv]
  exact (dist_pi_lt_iff (by positivity)).mpr fun j => by simpa [Real.dist_eq,Fin.init] using hv' j

end
end SharpLN.SmoothSA
