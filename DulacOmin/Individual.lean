module

public import DulacOmin.Singularity

@[expose] public section

/-! # Individual Dulac graphs for analytic fields in the original coordinates -/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface Hilbert16.Interior.Bridge

namespace DulacOmin
open Transport

/-- One arbitrarily small neighborhood works for every local outlet. -/
def IndividualPassage (T : Set Atom) (X : Plane → Plane) (o : Plane) : Prop :=
  ∀ W ∈ 𝓝 o, ∃ U, IsOpen U ∧ o ∈ U ∧ U ⊆ W ∧ Definable T U ∧
    Definable T (runSet X U) ∧
    (∀ B : Set Plane, o ∉ B → Definable T B → Definable T (firstHit X U B)) ∧
    ∀ (I J : Set ℝ) (i j : ℝ → Plane), Definable T I → Definable T J →
      IsCompact (closure I) → IsCompact (closure J) →
      AnalyticOnNhd ℝ i (closure I) → AnalyticOnNhd ℝ j (closure J) →
      o ∉ j '' J → Definable T (sectionGraph X U I J i j)

theorem individual_of_supply {T : Set Atom} (h : Supply T) {X : Plane → Plane} {o : Plane}
    (hx : SaddleOrNode X o) : IndividualPassage T X o := by
  intro W hw
  let g : Plane → Plane := fun p => p + o
  let f : Plane → Plane := fun p => p - o
  let Y := X ∘ g
  have gf (p) : g (f p) = p := sub_add_cancel _ _
  have fg (p) : f (g p) = p := add_sub_cancel_right _ _
  have dg (p) : HasFDerivAt g (ContinuousLinearMap.id ℝ Plane) p :=
    (hasFDerivAt_id p).add_const o
  have df (p) : HasFDerivAt f (ContinuousLinearMap.id ℝ Plane) p :=
    (hasFDerivAt_id p).sub_const o
  have hgo : Tendsto g (𝓝 0) (𝓝 o) := by simpa [g] using (dg 0).continuousAt.tendsto
  obtain ⟨_, hl, Z, hz, hn⟩ := elementary_local h (show Elementary Y from hx.centered)
  obtain ⟨V, ho, h₀, hs, hd, hr⟩ :=
    hl _ (Filter.inter_mem (hgo (Filter.inter_mem hw hx.1.eventually_analyticAt)) hz)
  let U := f ⁻¹' V
  have hgU : MapsTo g V U := by
    intro p hp
    change f (g p) ∈ V
    rwa [fg]
  have hfV : MapsTo f U V := fun _ hp => hp
  have hu (p) (hp : p ∈ U) : p ∈ W ∧ AnalyticAt ℝ X p := by
    have hh := (hs (hfV hp)).1
    change g (f p) ∈ W ∧ AnalyticAt ℝ X (g (f p)) at hh
    rwa [gf] at hh
  have hg : DefMap T univ g := DefMap.var.add (DefMap.const o)
  have hf : DefMap T univ f := DefMap.var.sub (DefMap.const o)
  have hdg (p) : fderiv ℝ g p (Y p) = X (g p) := by rw [(dg p).fderiv]; rfl
  have hdf (p) : fderiv ℝ f p (X p) = Y (f p) := by simp [(df p).fderiv,Y,gf]
  have hrun : Definable T (runSet X U) :=
    map_runSet (hg.restrict hd (subset_univ _)) hr
      (fun p _ => (dg p).differentiableAt) (fun p _ => (df p).differentiableAt)
      hgU hfV (fun p _ => gf p) (fun p _ => hdg p) (fun p _ => hdf p)
  have hit (B : Set Plane) (hb : o ∉ B) (hd' : Definable T B) :
      Definable T (firstHit X U B) := by
    refine firstHit_definable (fun p hp => (hu p hp).2) ?_ hrun hd'
    intro q hq hh
    have hm := run_map (fun p _ => (df p).differentiableAt) hfV (fun p _ => hdf p) hh
    have hq' : f q = 0 := hn _ (runs_mono hm (fun _ hp => (hs hp).2))
    exact hb ((sub_eq_zero.mp hq') ▸ hq)
  refine ⟨U, ho.preimage (continuous_id.sub continuous_const), by simpa [U,f] using h₀,
    fun p hp => (hu p hp).1, hf.test hd, hrun, hit, ?_⟩
  intro I J i j hI hJ hc hc' hi hj hN
  obtain ⟨_, _, hsI, _, hgi⟩ := compact_analytic_graph (T := T) hc hi
  obtain ⟨_, _, hsJ, _, hgj⟩ := compact_analytic_graph (T := T) hc' hj
  have h₁ := DefMap.restrict hgi hI (subset_closure.trans hsI)
  have h₂ := DefMap.restrict hgj hJ (subset_closure.trans hsJ)
  exact section_definable h₁ h₂ (hit _ hN h₂.image)

end DulacOmin
