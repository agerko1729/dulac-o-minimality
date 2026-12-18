module

public import SharpLN.SmoothConeArc

@[expose] public section

/-!
# Approximating a tangent vector from the original set

For a semialgebraic set, every differentiable arc velocity
in its closure is a limit of arc velocities inside the set.
The approximating arc may depend on the requested tolerance.
-/

namespace SharpLN.SmoothSA

open Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def velocities (Z : Set V) : Set (V × V) :=
  {p | ∃ g : ℝ → V, g 0 = p.1 ∧ HasDerivAt g p.2 0 ∧ ∀ᶠ t in 𝓝 0, g t ∈ Z}

theorem velocities_mono {Z W : Set V} (h : Z ⊆ W) : velocities Z ⊆ velocities W := by
  rintro p ⟨g,hg,hd,hm⟩
  exact ⟨g,hg,hd,hm.mono fun _ hy => h hy⟩

theorem velocity_at {Z : Set V} {g : ℝ → V} {t : ℝ} {v : V} (hd : HasDerivAt g v t)
    (hm : ∀ᶠ r in 𝓝 t, g r ∈ Z) : (g t,v) ∈ velocities Z := by
  let u := fun r : ℝ => r+t
  have h : HasDerivAt u 1 0 := (hasDerivAt_id 0).add_const t
  have he : u 0 = t := zero_add t
  refine ⟨g ∘ u,congrArg g he,?_,(he ▸ h.continuousAt.tendsto).eventually hm⟩
  have hh := (he.symm ▸ hd).scomp 0 h
  rw [one_smul] at hh
  exact hh

variable {m : ℕ} {S : Set (Space m)} {x u : Space m} {ε : ℝ} {a : ℕ → ℕ}

theorem near_ray_of_velocity (h : (x,u) ∈ velocities (closure S)) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y, NearRay S x u ε t y := by
  obtain ⟨g,hg,hd,hm⟩ := h
  have hb := hd.isLittleO.bound (half_pos he)
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds,hb.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hD ht'
  change 0 < t at ht'
  have he' : 0 < ε/2*t := mul_pos (half_pos he) ht'
  have h' : dist (g t) (x+t • u) ≤ ε/2*t := by
    simpa [dist_eq_norm,sub_add_eq_sub_sub,hg,abs_of_pos ht'] using hD
  obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.mp ht _ he'
  have hy'' : dist y (x+t • u) < ε*t := by
    rw [dist_comm] at hy'
    exact (dist_triangle _ (g t) _).trans_lt (by linarith)
  refine ⟨y,ht',hy,fun i => ?_⟩
  simpa [Real.dist_eq] using (dist_pi_lt_iff (mul_pos he ht')).mp hy'' i

theorem velocities_closure (ha : SmoothCover a) (hq : QE) (hS : SA (· ∈ S)) :
    velocities (closure S) ⊆ closure (velocities S) := by
  rintro ⟨x,u⟩ hv
  refine Metric.mem_closure_iff.mpr fun δ hδ => ?_
  let ε := δ/4
  have he : 0 < ε := div_pos hδ (by norm_num)
  obtain ⟨g,hg⟩ := cone_arc ha hq hS he (near_ray_of_velocity hv he).frequently
  let f := fun t : ℝ => ε*t + dist (x+t • u) x
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < δ := by simpa [f] using hδ
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < δ :=
    ((hf.tendsto 0).eventually (gt_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,h'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hg.and hb)
  let t := r/2
  have ht : t ∈ Ioo 0 r := ⟨half_pos hr, half_lt_self hr⟩
  obtain ⟨⟨hp,hd,hv'⟩,ht'⟩ := h' ht
  have hm : ∀ᶠ s in 𝓝 t, g s ∈ S :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun _ hs => (h' hs).1.1.2.1
  refine ⟨(g t,deriv g t),velocity_at hd.hasDerivAt hm,?_⟩
  rw [dist_comm,Prod.dist_eq]
  apply max_lt
  · exact (dist_triangle _ (x+t • u) _).trans_lt ((add_lt_add_left (hp.dist_lt he) _).trans ht')
  · exact hv'.trans (by unfold ε; linarith)

end
end SharpLN.SmoothSA
