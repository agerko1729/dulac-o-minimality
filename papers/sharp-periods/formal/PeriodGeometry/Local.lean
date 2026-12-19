module

public import PeriodGeometry.Lifted
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Horizontal sections on a preimage

A section locally induced by horizontal germs on the logarithmic
cover has constant coordinates on every connected component of
the preimage. The preimage need not be open or smooth.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix SharpLN.LN SharpPeriods.Exponential
open SharpPeriods.Boxes.Cover
open scoped Topology

namespace SharpPeriods.Horizontal

variable {n s r : ℕ} {R : ℝ}

theorem coordinates {𝕜 : Type*} [Field 𝕜] (x : Fin n → 𝕜) :
    x = ∑ j, x j • Pi.single j 1 := by
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h.symm]
  · simp

theorem fderiv_zero {x : Space n} {f : Space n → ℂ} (h : ∀ i, direction i f x = 0) :
    fderiv ℂ f x = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [coordinates v,map_sum]
  simp only [map_smul,show ∀ i, fderiv ℂ f x (Pi.single i 1) = 0 from h, smul_zero,
    Finset.sum_const_zero,_root_.zero_apply]

theorem locally_eq {U : Set (Space n)} (ho : IsOpen U) {X : Space n → Vector r}
    (hX : HolVec X U) (he : ∀ x ∈ U, ∀ i, dv i X x = 0) {x : Space n} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, X y = X x := by
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp ho x hx
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  funext a
  apply Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    ((hX a).mono hs).differentiableOn _ hy (Metric.mem_ball_self hε)
  intro z hz
  exact fderiv_zero fun i => congrFun (he z (hs hz) i) a

theorem constant_component {α β : Type*} [TopologicalSpace α] {f : α → β} {W : Set α}
    (h : ∀ x ∈ W, ∀ᶠ y in 𝓝[W] x, f y = f x) :
    ∀ x ∈ W, ∀ y ∈ connectedComponentIn W x, f y = f x := by
  intro x hx y hy
  let K := connectedComponentIn W x
  have hs : K ⊆ W := connectedComponentIn_subset _ _
  have : PreconnectedSpace K := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have h' : IsLocallyConstant (fun z : K => f z.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    have hh := eventually_nhdsWithin_iff.mp (h z.val (hs z.property))
    filter_upwards [(continuous_subtype_val.continuousAt (x := z)).eventually hh] with w hw
    exact hw (hs w.property)
  exact h'.apply_eq_of_preconnectedSpace ⟨y,hy⟩ ⟨x,mem_connectedComponentIn hx⟩

namespace System

variable (S : System n s r R)

def inverse (w : Space n) : Mat r := (S.connection.dual.fundamental.choose w)ᵀ

theorem inverse_spec : HolMat S.inverse (domain n s R) ∧ ∀ w ∈ domain n s R,
    S.inverse w * S.normalized w = 1 ∧ S.normalized w * S.inverse w = 1 ∧
      ∀ j, dm j S.inverse w = -(S.inverse w * S.lifted j w) := by
  let G := S.connection.dual.fundamental.choose
  have hG := S.connection.dual.fundamental.choose_spec
  refine ⟨hG.1.transpose,fun w hw => ?_⟩
  have he := S.connection.leftInverse S.normalized_spec hG w hw
  refine ⟨he,mul_eq_one_symm he,fun j => ?_⟩
  change dm j (fun w => (G w)ᵀ) w = -((G w)ᵀ * S.lifted j w)
  rw [dm_transpose,show dm j G w = dual S.lifted j w * G w from hG.2.1 w hw j]
  simp [dual,transpose_mul]

theorem locally_constant {U : Set (Space n)} (ho : IsOpen U) (hu : U ⊆ domain n s R)
    {X : Space n → Vector r} (hX : Section U S.lifted X) {w : Space n} (hw : w ∈ U) :
    ∀ᶠ y in 𝓝 w, S.inverse y *ᵥ X y = S.inverse w *ᵥ X w := by
  have hi : HolMat S.inverse U := fun i j => (S.inverse_spec.1 i j).mono hu
  apply locally_eq ho (hi.act hX.1) _ hw
  intro x hx j
  rw [dv_act hi hX.1 hx, (S.inverse_spec.2 x (hu hx)).2.2 j, hX.2 j x hx, neg_mulVec,
    mulVec_mulVec,neg_add_cancel]

variable {α : Type*} [TopologicalSpace α] (W : Set α) (w : α → Space n) (v : α → Vector r)

/-- A branch on an arbitrary test space, locally the restriction
of a solution on an open part of the cover. -/
def LocalSection : Prop :=
  ContinuousOn w W ∧ ∀ x ∈ W, ∃ U, IsOpen U ∧ U ⊆ domain n s R ∧ w x ∈ U ∧
    ∃ X, Section U S.lifted X ∧ ∀ᶠ y in 𝓝[W] x, v y = X (w y)

def coefficient (x : α) : Vector r := S.inverse (w x) *ᵥ v x

theorem coefficient_constant (h : S.LocalSection W w v) :
    ∀ x ∈ W, ∀ y ∈ connectedComponentIn W x, S.coefficient w v y = S.coefficient w v x := by
  apply constant_component
  intro x hx
  obtain ⟨U,ho,hu,hw,X,hX,hv⟩ := h.2 x hx
  have h0 : v x = X (w x) := (eventually_nhdsWithin_iff.mp hv).self_of_nhds hx
  filter_upwards [hv,(h.1 x hx).eventually (S.locally_constant ho hu hX hw)] with y hy he
  simpa only [coefficient,h0,hy] using he

omit [TopologicalSpace α] in
theorem coefficient_apply {x : α} (hw : w x ∈ domain n s R) :
    S.normalized (w x) *ᵥ S.coefficient w v x = v x := by
  rw [coefficient,mulVec_mulVec,(S.inverse_spec.2 _ hw).2.1,one_mulVec]

end System

end SharpPeriods.Horizontal