module

public import SharpLN.ExpCrossing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Compact components and one exponential descent

For each compact component and prescribed fiber, choose a lexicographic
maximum. At this point there is no smooth arc in the fiber of the test
having a first varying coordinate with nonzero derivative, all earlier
coordinate derivatives vanishing nearby.

In the exponential descent, this gives a bound if all points outside the
selected pieces admit such an arc, and dropping the last row on each
selected piece leaves a discrete or transverse intersection. Constructing
a controlled partition with these properties is a separate obligation.
-/

@[expose] public section

noncomputable section

namespace SharpLN.ExpCrossing

open Set Filter
open scoped Topology

set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X] {S : Set X} {c : ℕ → X → ℝ} {m : ℕ}

/-- Lexicographic maximum through the first `m` coordinates. -/
def Peak (c : ℕ → X → ℝ) (m : ℕ) (S : Set X) (p : X) : Prop :=
  ∀ i < m, ∀ z ∈ S, (∀ j < i, c j z = c j p) → c i z ≤ c i p

theorem compact_peak (hS : IsCompact S) (hne : S.Nonempty)
    (hc : ∀ i < m, Continuous (c i)) : ∃ p ∈ S, Peak c m S p := by
  induction m generalizing S c with
  | zero =>
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, by simp [Peak]⟩
  | succ m ih =>
      have h₀ := hc 0 (by omega)
      obtain ⟨y, hy, hymax⟩ := hS.exists_isMaxOn hne h₀.continuousOn
      let M := S ∩ {u | c 0 u = c 0 y}
      have hm : IsCompact M := hS.inter_right (isClosed_eq h₀ continuous_const)
      obtain ⟨p, hp, hnext⟩ := ih (c := fun i => c (i + 1)) hm ⟨y, hy, rfl⟩
        (fun i hi => hc (i + 1) (by omega))
      refine ⟨p, hp.1, ?_⟩
      intro i hi z hz he
      cases i with
      | zero => exact (hymax hz).trans_eq hp.2.symm
      | succ i =>
          have hzm : z ∈ M := ⟨hz, (he 0 (by omega)).trans hp.2⟩
          exact hnext i (by omega) z hzm (fun j hj => he (j + 1) (by omega))

/-- The local arc produced by a nonzero tangent direction and constant
rank tests for the earlier coordinates in §6.3. -/
def Moving (c : ℕ → X → ℝ) (m : ℕ) (S : Set X) (z : X) : Prop :=
  ∃ i < m, ∃ (a b : ℝ) (γ : ℝ → X), 0 ∈ Ioo a b ∧ γ 0 = z ∧
    ContinuousOn γ (Ioo a b) ∧ MapsTo γ (Ioo a b) S ∧
    (∀ j < i, ∀ t ∈ Ioo a b, HasDerivAt (c j ∘ γ) 0 t) ∧
    ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (c i ∘ γ) d 0

/-- A peak on a component in a prescribed fiber precludes any motion
within the fiber as above. The arc is automatically in that component. -/
theorem Peak.stationary {F : Set X} {p z : X}
    (hz : z ∈ connectedComponentIn S p)
    (hm : Peak c m (connectedComponentIn S p ∩ F) z) :
    ¬ Moving c m (S ∩ F) z := by
  rintro ⟨i, hi, a, b, γ, h0, hγ, hc, hS, he, d, hd, hdv⟩
  have hin : γ '' Ioo a b ⊆ connectedComponentIn S p := by
    rw [connectedComponentIn_eq hz]
    refine (isPreconnected_Ioo.image γ hc).subset_connectedComponentIn ⟨0, h0, hγ⟩ ?_
    exact image_subset_iff.mpr fun t ht => (hS ht).1
  have hmax : IsLocalMax (c i ∘ γ) 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    change c i (γ t) ≤ c i (γ 0)
    rw [hγ]
    apply hm i hi (γ t) ⟨hin ⟨t, ht, rfl⟩, (hS ht).2⟩
    intro j hj
    have hh := he j hj
    rw [← hγ]
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hh s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hh s hs).deriv) ht h0
  exact hd (hmax.hasDerivAt_eq_zero hdv)

/-- Fiber extrema, with no finiteness assumption on the components. -/
theorem stationary_fiber {F : Set X} {p : X}
    (hS : IsCompact S) (hp : p ∈ S) (hf : IsClosed F)
    (hinter : (connectedComponentIn S p ∩ F).Nonempty) (hc : ∀ i < m, Continuous (c i)) :
    ∃ z ∈ connectedComponentIn S p ∩ F, ¬ Moving c m (S ∩ F) z := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hk : IsCompact (connectedComponentIn S p) := by
    rw [connectedComponentIn_eq_image hp]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  obtain ⟨z, hz, hm⟩ := compact_peak (hk.inter_right hf) hinter hc
  exact ⟨z, hz, hm.stationary hz.1⟩

/-- Select distinct representatives in the prescribed hitting set. -/
theorem component_bound_of_hits {U : Set X}
    (h : ∀ p ∈ S, (connectedComponentIn S p ∩ U).Nonempty) :
    ENat.card (ConnectedComponents S) ≤ U.encard := by
  have hit (q : ConnectedComponents S) :
      ∃ z : S, ConnectedComponents.mk z = q ∧ z.val ∈ U := by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe q
    obtain ⟨z, hz, hz'⟩ := h p p.2
    rw [connectedComponentIn_eq_image p.2] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨w, ConnectedComponents.coe_eq_coe'.mpr hw, hz'⟩
  choose z hz hz' using hit
  let f (q : ConnectedComponents S) : U := ⟨(z q).val, hz' q⟩
  have hi : Function.Injective f := by
    intro i j he
    have hv : (z i).val = (z j).val := congrArg (fun u : U => u.val) he
    exact (hz i).symm.trans ((congrArg ConnectedComponents.mk (Subtype.ext hv)).trans (hz j))
  exact ENat.card_le_card_of_injective hi

/-- Bound compact components by the cardinality of the selected pieces.
For points outside the pieces, it suffices to exhibit a moving arc. -/
theorem compact_component_bound {U : Set X} (hS : IsCompact S)
    (hc : ∀ i < m, Continuous (c i)) (hmove : ∀ z ∈ S, z ∉ U → Moving c m S z) :
    ENat.card (ConnectedComponents S) ≤ U.encard := by
  apply component_bound_of_hits
  intro p hp
  have hi : (connectedComponentIn S p ∩ univ).Nonempty :=
    ⟨p, mem_connectedComponentIn hp, mem_univ _⟩
  obtain ⟨z, hz, hn⟩ := stationary_fiber hS hp isClosed_univ hi hc
  rw [inter_univ] at hn
  refine ⟨z, hz.1, ?_⟩
  by_contra h
  exact hn (hmove z (connectedComponentIn_subset _ _ hz.1) h)

/-- One geometric descent for compact tests. The number of components
after imposing row `j` is bounded by the sum of the component counts
on transverse pieces before imposing that row. -/
theorem prefix_component_step [T2Space X] {r n : ℕ}
    {x y : Fin r → X → ℝ} (hx : ∀ i, Continuous (x i)) (hy : ∀ i, Continuous (y i))
    (j : Fin r) {A : Set X} (hA : IsCompact A) (T : Fin n → Set X)
    (hT : ∀ i, TransversePiece x y j (T i)) (hc : ∀ i < m, Continuous (c i))
    (hmove : ∀ z ∈ A ∩ prefixSet x y (j.val + 1), (∀ i, z ∉ T i) →
      Moving c m (A ∩ prefixSet x y (j.val + 1)) z) :
    ENat.card (ConnectedComponents ↥(A ∩ prefixSet x y (j.val + 1))) ≤
      ∑ i, ENat.card (ConnectedComponents ↥(T i ∩ prefixSet x y j.val)) := by
  let U (i : Fin n) := T i ∩ prefixSet x y (j.val + 1)
  have hcomp : IsCompact (A ∩ prefixSet x y (j.val + 1)) :=
    hA.inter_right (isClosed_prefix hx hy _)
  calc
    _ ≤ (⋃ i, U i).encard := compact_component_bound hcomp hc (by
      intro z hz hn
      exact hmove z hz fun i hi => hn (mem_iUnion_of_mem i ⟨hi, hz.2⟩))
    _ ≤ ∑ i, (U i).encard := by
      simpa using Finset.set_encard_biUnion_le Finset.univ U
    _ ≤ _ := Finset.sum_le_sum fun i _ => prefix_piece_bound (hT i)

end SharpLN.ExpCrossing
