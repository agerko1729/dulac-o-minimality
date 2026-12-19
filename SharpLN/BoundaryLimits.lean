module

public import SharpLN.Primitive
import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

/-!
# Boundary coverage persists under compact limits (§8.1)

In a convex support (for example the closed cube), the limit
of any sequence of compact walls covering the relative boundaries
still covers the relative boundary of the limit. Coverage by the
approximants is required only eventually in a neighborhood of
each point under consideration.
-/

namespace SharpLN.Presentation

open LN Set TopologicalSpace Filter Metric
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n : ℕ} {I : Type*} {l : Filter I} [l.NeBot]
variable {p q : I → Compact n} {K L : Compact n} {U Q : Set (RealSpace n)}

/-- Relative boundary of a closed subset of a support. -/
def rim (Q : Set (RealSpace n)) (K : Compact n) :=
  (K : Set (RealSpace n)) ∩ closure (Q \ (K : Set (RealSpace n)))

/-- A connected set in the support which meets both the closed
input and its complement also meets the relative boundary. -/
theorem hits_rim {V : Set (RealSpace n)} (hc : IsPreconnected V) (hv : V ⊆ Q)
    (h₁ : (V ∩ (K : Set (RealSpace n))).Nonempty)
    (h₂ : (V \ (K : Set (RealSpace n))).Nonempty) : (V ∩ rim Q K).Nonempty := by
  have hs : V ⊆ (K : Set (RealSpace n)) ∪ closure (Q \ (K : Set (RealSpace n))) := by
    intro x hx
    by_cases h : x ∈ K
    · exact Or.inl h
    · exact Or.inr (subset_closure ⟨hv hx, h⟩)
  obtain ⟨y, hy, hy'⟩ := h₂
  exact isPreconnected_closed_iff.mp hc _ _ K.isCompact.isClosed isClosed_closure hs h₁
    ⟨y, hy, subset_closure ⟨hv hy, hy'⟩⟩

theorem boundary_limit (hp : Tendsto p l (𝓝 K)) (hq : Tendsto q l (𝓝 L))
    (hQ : Convex ℝ Q) (hs : ∀ᶠ i in l, (p i : Set (RealSpace n)) ⊆ Q)
    (hwall : ∀ x ∈ U, ∃ r > 0, ∀ᶠ i in l, ball x r ∩ rim Q (p i) ⊆ q i) :
    U ∩ rim Q K ⊆ L := by
  rintro x ⟨hxU, hx, hx'⟩
  by_contra hn
  obtain ⟨r, hr, he⟩ := hwall x hxU
  obtain ⟨s, hs', hsub⟩ := Metric.isOpen_iff.mp L.isCompact.isClosed.isOpen_compl x hn
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hr hs')
  have htr := ht'.trans_le (min_le_left _ _)
  have hts := ht'.trans_le (min_le_right _ _)
  have hd : (L : Set (RealSpace n)) ⊆ (closedBall x t)ᶜ :=
    fun _ hz hz' => hsub (closedBall_subset_ball hts hz') hz
  have hd' := hq.eventually ((Compacts.isOpen_subsets_of_isOpen
    isClosed_closedBall.isOpen_compl).mem_nhds hd)
  let V := ball x t
  have hv : IsOpen V := isOpen_ball
  have hxv : x ∈ V := mem_ball_self ht
  obtain ⟨y, hyv, hy, hy'⟩ := mem_closure_iff.mp hx' V hv hxv
  have hyK : (K : Set (RealSpace n)) ⊆ ({y} : Set (RealSpace n))ᶜ := by
    intro z hz he
    exact hy' (mem_singleton_iff.mp he ▸ hz)
  have ha := hp.eventually ((Compacts.isOpen_subsets_of_isOpen isClosed_singleton.isOpen_compl).mem_nhds hyK)
  have hb := hp.eventually ((Compacts.isOpen_inter_nonempty_of_isOpen hv).mem_nhds ⟨x, hx, hxv⟩)
  obtain ⟨i, hwall, hsupport, hdis, havoid, z, hz, hzv⟩ := (he.and (hs.and (hd'.and (ha.and hb)))).exists
  have hc : IsPreconnected (Q ∩ V) := (hQ.inter (convex_ball _ _)).isPreconnected
  obtain ⟨w, ⟨_, hw⟩, hw'⟩ := hits_rim hc inter_subset_left
    ⟨z, ⟨hsupport hz, hzv⟩, hz⟩ ⟨y, ⟨hy, hyv⟩, fun h => havoid h (mem_singleton _)⟩
  exact hdis (hwall ⟨ball_subset_ball htr.le hw, hw'⟩) (ball_subset_closedBall hw)

/-- Simultaneous convergence of finitely many walls permits
labels to change along the sequence. -/
theorem labeled_boundary_limit {D : ℕ} {w : I → Fin D → Compact n} {W : Fin D → Compact n}
    (hp : Tendsto p l (𝓝 K)) (hw : ∀ j, Tendsto (fun i => w i j) l (𝓝 (W j)))
    (hQ : Convex ℝ Q) (hs : ∀ᶠ i in l, (p i : Set (RealSpace n)) ⊆ Q)
    (hwall : ∀ x ∈ U, ∃ r > 0, ∀ᶠ i in l, ∀ y ∈ ball x r ∩ rim Q (p i), ∃ j, y ∈ w i j) :
    ∀ x ∈ U ∩ rim Q K, ∃ j, x ∈ W j := by
  have hq := ((continuous_parts Finset.univ).tendsto W).comp (tendsto_pi_nhds.mpr hw)
  have hc : U ∩ rim Q K ⊆ (↑(Finset.univ.sup W) : Set (RealSpace n)) := by
    refine boundary_limit hp hq hQ hs ?_
    intro x hx
    obtain ⟨r, hr, hh⟩ := hwall x hx
    refine ⟨r, hr, hh.mono fun i hi y hy => ?_⟩
    obtain ⟨j, hj⟩ := hi y hy
    exact (mem_parts _ _ _).mpr ⟨j, Finset.mem_univ _, hj⟩
  intro x hx
  obtain ⟨j, _, hj⟩ := (mem_parts _ _ _).mp (hc hx)
  exact ⟨j, hj⟩

end

end SharpLN.Presentation
