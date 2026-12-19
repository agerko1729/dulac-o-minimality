module

public import SharpPfaffian.Geometry.AnalyticLift

@[expose] public section

/-!
# Locally triangular analytic rows

On the attained graph an open neighborhood suffices.
The row can have other branches over the same prefix,
and need not be independent of later states on its
entire original domain.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {p n : ℕ}

def samePrefix (i : Fin n) (z w : RealSpace (p+n)) :=
  project (left p n) z = project (left p n) w ∧
    ∀ j ≤ i, z (right p n j) = w (right p n j)

def localRule (i : Fin n) (q : RealSpace (p+n) → RealSpace p) (z : RealSpace (p+n)) :=
  ∃ V ∈ 𝓝 z, ∀ a ∈ V, ∀ b ∈ V, samePrefix i a b → q a = q b

def ruleDomain (i : Fin n) (W : Set (RealSpace (p+n))) (q : RealSpace (p+n) → RealSpace p) :=
  {z ∈ W | localRule i q z}

theorem ruleDomain_open (i : Fin n) {W : Set (RealSpace (p+n))}
    (q : RealSpace (p+n) → RealSpace p) (hw : IsOpen W) : IsOpen (ruleDomain i W q) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  obtain ⟨V,hV,h⟩ := hz.2
  obtain ⟨T,hs,ho,ht⟩ := mem_nhds_iff.mp hV
  filter_upwards [hw.mem_nhds hz.1,ho.mem_nhds ht] with y hy hy'
  exact ⟨hy,V,Filter.mem_of_superset (ho.mem_nhds hy') hs,h⟩

theorem pair_near {m : ℕ} {z : RealSpace m} {P : RealSpace m → RealSpace m → Prop} :
    (∀ᶠ y in 𝓝 (join (z,z)), P (project (left m m) y) (project (right m m) y)) ↔
      ∃ V ∈ 𝓝 z, ∀ a ∈ V, ∀ b ∈ V, P a b := by
  constructor
  · intro h
    have hp : ∀ᶠ x in 𝓝 (z,z), P x.1 x.2 := by
      filter_upwards [(continuous_join.tendsto (z,z)) h] with x hx
      obtain ⟨u,v⟩ := x
      simpa only [mem_preimage,mem_ofPred_eq,left_join,right_join] using hx
    obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp hp
    exact ⟨U ∩ V,Filter.inter_mem hU hV,fun a ha b hb => h (show (a,b) ∈ U ×ˢ V from ⟨ha.1,hb.2⟩)⟩
  · rintro ⟨V,hV,h⟩
    have hx := (continuous_project (left m m)).tendsto (join (z,z))
    have hy := (continuous_project (right m m)).tendsto (join (z,z))
    rw [left_join] at hx
    rw [right_join] at hy
    filter_upwards [hx hV,hy hV] with w h₁ h₂
    exact h _ h₁ _ h₂

/-- Data of a row on an open domain. Analyticity is
required throughout that domain, local triangularity
only along the graph of the solution. -/
structure AnalyticRow (A : Assignment) (G : Set (RealSpace p)) (g : RealSpace p → RealSpace n)
    (i : Fin n) (W : Set (RealSpace (p+n))) (q : RealSpace (p+n) → RealSpace p) (F D : ℕ) : Prop where
  open_set : IsOpen W
  domain : Cost A (p+n) W F D
  coefficient : ∀ k, Cost A (p+n+1) (sectionGraph W (fun x => q x k)) F D
  analytic : AnalyticOnNhd ℝ q W
  attained : ∀ x ∈ G, join (x,g x) ∈ ruleDomain i W q
  equation : ∀ x ∈ G, ∀ v, fderiv ℝ (fun x => g x i) x v = ∑ k, q (join (x,g x)) k * v k

end
end SharpLN.Triangular
