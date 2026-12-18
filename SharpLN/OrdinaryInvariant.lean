module

public import SharpLN.OrdinaryCommutator
public import Mathlib.Topology.LocallyClosed

@[expose] public section

/-!
# Tangent partitions and invariant subsets

In a finite locally closed partition, a continuous parametrized
set has an open subpatch in some member. When a vector field
is induced from the parameter space, this member cannot be
everywhere transverse to the field. Iterates of every common
equation vanish on the closure of the field-tangent members.
-/

namespace SharpLN.Ordinary

open Set Function Filter MvPolynomial
open scoped Topology

noncomputable section

set_option autoImplicit false

private theorem subpatch {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} (S : ι → Set Y) (hl : ∀ i, IsLocallyClosed (S i)) (f : X → Y) (A : Finset ι)
    {U : Set X} (ho : IsOpen U) (hn : U.Nonempty) (hf : ContinuousOn f U)
    (hc : ∀ x ∈ U, ∃ i ∈ A, f x ∈ S i) :
    ∃ i, ∃ V : Set X, V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧ MapsTo f V (S i) := by
  classical
  induction A using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨x, hx⟩ := hn
    simpa using hc x hx
  | @insert i A _ ih =>
    have aux (V : Set X) (hs : V ⊆ U) (hv : IsOpen V) (hn' : V.Nonempty)
        (ha : ∀ x ∈ V, f x ∉ S i) :
        ∃ j, ∃ W : Set X, W ⊆ U ∧ IsOpen W ∧ W.Nonempty ∧ MapsTo f W (S j) := by
      have h' (x : X) (hx : x ∈ V) : ∃ j ∈ A, f x ∈ S j := by
        obtain ⟨j,hj,hm⟩ := hc x (hs hx)
        exact ⟨j, (Finset.mem_insert.mp hj).resolve_left (fun he => ha x hx (he ▸ hm)), hm⟩
      obtain ⟨j,W,hW,hw⟩ := ih hv hn' (hf.mono hs) h'
      exact ⟨j,W,hW.trans hs,hw⟩
    by_cases h : ∀ x ∈ U, f x ∉ S i
    · exact aux U Subset.rfl ho hn h
    push Not at h
    obtain ⟨x,hx,hxi⟩ := h
    obtain ⟨O,C,hO,hC,he⟩ := hl i
    let V := U ∩ f ⁻¹' O
    have hv := hf.isOpen_inter_preimage ho hO
    have hxv : x ∈ V := ⟨hx, (he ▸ hxi).1⟩
    by_cases hh : ∀ x ∈ V, f x ∈ C
    · exact ⟨i,V, inter_subset_left, hv, ⟨x,hxv⟩, fun y hy => he.symm ▸ ⟨hy.2,hh y hy⟩⟩
    push Not at hh
    obtain ⟨y,hy,hy'⟩ := hh
    exact aux (U ∩ f ⁻¹' Cᶜ) inter_subset_left (hf.isOpen_inter_preimage ho hC.isOpen_compl)
      ⟨y,hy.1,hy'⟩ (fun _ hz hm => hz.2 (he ▸ hm).2)

variable {σ : Type} [Fintype σ]

/-- Every local defining equation of the piece kills the field. -/
def Tangent (V : PolyField σ) (S : Set (σ → ℝ)) (x : σ → ℝ) : Prop :=
  ∀ f : (σ → ℝ) → ℝ, DifferentiableAt ℝ f x → (∀ y ∈ S, f y = 0) →
    fderiv ℝ f x (value V x) = 0

/-- The tangency label is constant on each locally closed member. -/
structure TangentCover (V : PolyField σ) (Z : Set (σ → ℝ)) where
  count : ℕ
  piece : Fin count → Set (σ → ℝ)
  locClosed : ∀ i, IsLocallyClosed (piece i)
  cover : ∀ x ∈ Z, ∃ i, x ∈ piece i
  sub : ∀ i, piece i ⊆ Z
  same : ∀ i x, x ∈ piece i → Tangent V (piece i) x → ∀ y ∈ piece i, Tangent V (piece i) y

namespace TangentCover

variable {V : PolyField σ} {Z : Set (σ → ℝ)} (C : TangentCover V Z)

/-- The closed support selected by the tangent labels. -/
def support := closure {x | ∃ i, x ∈ C.piece i ∧ Tangent V (C.piece i) x}

theorem flat {p : MvPolynomial σ ℝ} (hp : ∀ x ∈ Z, eval x p = 0)
    {x : σ → ℝ} (hx : x ∈ C.support) : p ∈ flatIdeal V x := by
  intro n
  let P := PathPolynomial.test V p
  have hc : IsClosed {x | eval x (P n) = 0} :=
    isClosed_eq (continuous_iff_continuousAt.mpr fun z => (polynomial_deriv _ z).continuousAt) continuous_const
  refine closure_minimal ?_ hc hx
  rintro y ⟨i,hy,ht⟩
  have h (m : ℕ) : ∀ z ∈ C.piece i, eval z (P m) = 0 := by
    induction m with
    | zero => exact fun z hz => hp z (C.sub i hz)
    | succ m ih =>
      intro z hz
      have hd := polynomial_deriv (P m) z
      have he := C.same i y hy ht z hz _ hd.differentiableAt ih
      rw [hd.fderiv] at he
      exact (gradient_diff V (P m) z).symm.trans he
  exact h n y hy

theorem mapsTo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (ho : IsOpen U) {g : E → σ → ℝ}
    (hg : ∀ x ∈ U, DifferentiableAt ℝ g x) (hz : MapsTo g U Z)
    (hv : ∀ x ∈ U, ∃ v, fderiv ℝ g x v = value V (g x)) : MapsTo g U C.support := by
  intro x hx
  by_contra hn
  let W := U ∩ g ⁻¹' C.supportᶜ
  have hc : ContinuousOn g U := fun y hy => (hg y hy).continuousAt.continuousWithinAt
  have hw : IsOpen W := hc.isOpen_inter_preimage ho isClosed_closure.isOpen_compl
  have hs : ∀ y ∈ W, ∃ i ∈ Finset.univ, g y ∈ C.piece i := by
    intro y hy
    obtain ⟨i,hi⟩ := C.cover _ (hz hy.1)
    exact ⟨i,Finset.mem_univ _,hi⟩
  obtain ⟨i,O,hO,ho',⟨y,hy⟩,hm⟩ := subpatch C.piece C.locClosed g _ hw ⟨x,hx,hn⟩
    (hc.mono inter_subset_left) hs
  have hgy := hg y (hO hy).1
  obtain ⟨v,hv'⟩ := hv y (hO hy).1
  have ht : Tangent V (C.piece i) (g y) := by
    intro f hf he
    have hfg : f ∘ g =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.mem_of_superset (ho'.mem_nhds hy) fun _ h => he _ (hm h)
    have h := DFunLike.congr_fun (hfg.fderiv_eq (𝕜 := ℝ)) v
    simpa only [fderiv_comp y hf hgy, ContinuousLinearMap.comp_apply, hv', fderiv_const_apply,
      zero_apply] using h
  exact (hO hy).2 (subset_closure ⟨i,hm hy,ht⟩)

end TangentCover

end
end SharpLN.Ordinary
