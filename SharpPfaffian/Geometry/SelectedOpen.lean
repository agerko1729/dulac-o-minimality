module

public import SharpPfaffian.Geometry.FrontSections
public import SharpPfaffian.Geometry.RecoveryTopology

@[expose] public section

/-!
# Selecting a fiber component by a continuous section

For an open set, the union of the components selected by a
continuous section is open. Inside a small ball, two points
of the same slice are connected. Translating one point by
an offset in the kernel extends that argument to nearby
fibers. No definability of the selecting section is needed.
-/

namespace SharpLN.Triangular

open LN Presentation Set Metric Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n p : ℕ} (π : RealSpace n →L[ℝ] RealSpace p)
  (E : Set (RealSpace n)) (g : RealSpace p → RealSpace n)

def selected := {y | y ∈ connectedComponentIn (vertical π E (π y)) (g (π y))}

theorem selected_sub : selected π E g ⊆ E := fun _ hz => (connectedComponentIn_subset _ _ hz).1

theorem selected_vertical (x : RealSpace p) :
    vertical π (selected π E g) x = connectedComponentIn (vertical π E x) (g x) := by
  ext z
  constructor
  · rintro ⟨h,h'⟩
    change π z = x at h'
    change z ∈ connectedComponentIn _ _ at h
    rwa [h'] at h
  · intro h
    have he : π z = x := (connectedComponentIn_subset _ _ h).2
    exact ⟨by change z ∈ connectedComponentIn _ _; rwa [he],he⟩

variable {π E g}

theorem selected_of_slice {S : Set (RealSpace n)} {x : RealSpace p} (hc : IsPreconnected S)
    (hs : S ⊆ vertical π E x) (hn : (S ∩ selected π E g).Nonempty) : S ⊆ selected π E g := by
  obtain ⟨z,hz,hz'⟩ := hn
  have h : z ∈ connectedComponentIn (vertical π E x) (g x) := by
    rw [← selected_vertical]
    exact ⟨hz',(hs hz).2⟩
  have ht := hc.subset_connectedComponentIn hz hs
  rw [← connectedComponentIn_eq h,← selected_vertical] at ht
  exact ht.trans inter_subset_left

private theorem ball_hit {c a b : RealSpace n} {r : ℝ} (hr : ball c r ⊆ E)
    (ha : a ∈ ball c r) (hb : b ∈ ball c r) (he : π a = π b) (hs : b ∈ selected π E g) :
    a ∈ selected π E g := by
  have h : IsPreconnected (vertical π (ball c r) (π b)) :=
    ((convex_ball c r).inter ((convex_singleton (π b)).linear_preimage π.toLinearMap)).isPreconnected
  exact selected_of_slice h (inter_subset_inter_left _ hr) ⟨b,⟨hb,rfl⟩,hs⟩ ⟨ha,he⟩

theorem selected_point {x : RealSpace p} (h : g x ∈ vertical π E x) : g x ∈ selected π E g := by
  have hh : g x ∈ vertical π (selected π E g) x := by
    rw [selected_vertical]; exact mem_connectedComponentIn h
  exact hh.1

private theorem interior_selected_point (he : IsOpen E) {G : Set (RealSpace p)} (ho : IsOpen G)
    (hg : ContinuousOn g G) (hs : ∀ x ∈ G, g x ∈ vertical π E x) {x : RealSpace p} (hx : x ∈ G) :
    g x ∈ interior (selected π E g) := by
  have ht := hs x hx
  have hi : π (g x) = x := ht.2
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp he _ ht.1
  have ha := (hg x hx).continuousAt (ho.mem_nhds hx)
  have hp : Tendsto π (𝓝 (g x)) (𝓝 x) := by simpa only [hi] using π.continuous.tendsto (g x)
  have hb' := ball_mem_nhds (g x) hr
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [hb',hp (ho.mem_nhds hx),(ha.tendsto.comp hp) hb'] with z hz hz' hz''
  have hj := hs _ hz'
  exact ball_hit hb hz hz'' (show π (g (π z)) = π z from hj.2).symm (selected_point hj)

private theorem interior_selected_slice (he : IsOpen E) {x : RealSpace p} {z : RealSpace n}
    (hz : z ∈ vertical π E x) (hc : z ∈ closure (vertical π (interior (selected π E g)) x)) :
    z ∈ interior (selected π E g) := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp he _ hz.1
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff.mp hc _ isOpen_ball (mem_ball_self hr)
  let t := fun v => v-z+w
  have ht : Continuous t := (continuous_id.sub continuous_const).add continuous_const
  have ht' : t z = w := by simp [t]
  have heq : π z = π w := (show π z = x from hz.2).trans (show π w = x from hw'.2).symm
  have h₁ : ∀ v, π (t v) = π v := by intro v; simp [t,heq]
  have h₂ : Tendsto t (𝓝 z) (𝓝 w) := by simpa only [ht'] using ht.tendsto z
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [ball_mem_nhds z hr,h₂ (isOpen_ball.mem_nhds hw),
    h₂ (isOpen_interior.mem_nhds hw'.1)] with v hv hv' hv''
  exact ball_hit hb hv hv' (h₁ _).symm (interior_subset hv'')

theorem selected_open (he : IsOpen E) {G : Set (RealSpace p)} (ho : IsOpen G)
    (hb : E ⊆ π ⁻¹' G) (hg : ContinuousOn g G) (hs : ∀ x ∈ G, g x ∈ vertical π E x) :
    IsOpen (selected π E g) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => mem_interior_iff_mem_nhds.mp ?_
  let x := π z
  let C := connectedComponentIn (vertical π E x) (g x)
  let V := interior (selected π E g)
  let D := closure (vertical π V x)
  have hx : x ∈ G := hb (selected_sub π E g hz)
  have ht : C ⊆ D ∪ Vᶜ := by
    intro y hy
    by_cases hv : y ∈ V
    · exact .inl (subset_closure ⟨hv,(connectedComponentIn_subset _ _ hy).2⟩)
    · exact .inr hv
  have hv : C ∩ (D ∩ Vᶜ) = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hh =>
    hh.2.2 (interior_selected_slice he (connectedComponentIn_subset _ _ hh.1) hh.2.1)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp (show IsPreconnected C from
    isPreconnected_connectedComponentIn) D Vᶜ isClosed_closure isOpen_interior.isClosed_compl ht hv with h | h
  · exact interior_selected_slice he (connectedComponentIn_subset _ _ hz) (h hz)
  · exact (h (mem_connectedComponentIn (hs x hx)) (interior_selected_point he ho hg hs hx)).elim

end
end SharpLN.Triangular
