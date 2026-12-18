module

public import SharpLN.ConeImplicit
public import SharpLN.DegreeBranch

/-!
# A closed cone and its inverse branches

The top parametrization has a continuous local inverse.
In its coordinates the cone is given by active smooth
equations and membership in a residual region.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree

open Set Filter Function
open scoped Topology

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem branch_on {K : Set X} {f : X → Y} {x : K} (s : Set Y) (q : Y → X)
    (ht : Tendsto q (𝓝 (f x.val)) (𝓝 x.val))
    (hr : ∀ᶠ z in 𝓝 (f x.val), z ∈ s → q z ∈ K ∧ f (q z) = z)
    (hl : ∀ᶠ u in 𝓝 x.val, u ∈ K → f u ∈ s ∧ q (f u) = u) :
    ∃ c : Branch (fun x : K => f x.val) x, c.side = s := by
  classical
  let Q : Y → K := fun z => if h : q z ∈ K then ⟨q z,h⟩ else x
  have he (z) (hz : q z ∈ K) : (Q z).val = q z := by simp [Q,hz]
  have hr' := eventually_nhdsWithin_iff.mpr hr
  refine ⟨⟨s,Q,?_,?_,?_⟩,rfl⟩
  · apply tendsto_subtype_rng.mpr
    exact (ht.mono_left nhdsWithin_le_nhds).congr' (hr'.mono fun z hz => (he z hz.1).symm)
  · exact hr'.mono fun z hz => (congrArg f (he z hz.1)).trans hz.2
  · filter_upwards [(continuous_subtype_val.tendsto x).eventually hl] with u hu
    obtain ⟨h₁,h₂⟩ := hu u.prop
    exact ⟨h₁,Subtype.ext ((he _ (h₂.symm ▸ u.prop)).trans h₂)⟩

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

structure TargetChart (f : X → E) (x : X) where
  inv : E → X
  tendsto : Tendsto inv (𝓝 (f x)) (𝓝 x)
  forward : ContinuousAt f x
  right : ∀ᶠ z in 𝓝 (f x), f (inv z) = z
  left : ∀ᶠ y in 𝓝 x, inv (f y) = y

def push (f : X → E) (V : T →L[ℝ] E) (u : X × T) := f u.1 + V u.2

def restrictPush (f : X → E) (V : T →L[ℝ] E) (K : Set (X × T)) (x : K) := push f V x.val

variable {f : X → E} {A : E → T} {V : T →L[ℝ] E} {K : Set (X × T)} {x : K}

theorem Solution.branch (c : Solution A V (restrictPush f V K x) x.val.2)
    (u : TargetChart f x.val.1) (H : Set (E × T))
    (hk : ∀ᶠ z in 𝓝 x.val, z ∈ K ↔ A (f z.1) = 0 ∧ (f z.1,z.2) ∈ H) :
    ∃ b : Branch (restrictPush f V K) x, b.side = {z | (c.foot z,c.inv z) ∈ H} := by
  let y := restrictPush f V K x
  have he : c.foot y = f x.val.1 := by rw [c.foot_eq]; exact add_sub_cancel_right _ _
  have ht : Tendsto c.foot (𝓝 y) (𝓝 (f x.val.1)) := he ▸ c.foot_smooth.continuousAt.tendsto
  let q := fun z => (u.inv (c.foot z),c.inv z)
  have hi := c.smooth.continuousAt.tendsto
  rw [c.eq] at hi
  have hq : Tendsto q (𝓝 y) (𝓝 x.val) :=
    (u.tendsto.comp ht).prodMk_nhds hi
  apply branch_on (f := push f V) _ q hq
  · filter_upwards [hq.eventually hk,c.right,ht.eventually u.right] with z hz hzero he hH
    refine ⟨hz.mpr ?_,?_⟩
    · change A (f (u.inv (c.foot z))) = 0 ∧ (f (u.inv (c.foot z)),c.inv z) ∈ H
      rw [he]
      exact ⟨hzero,hH⟩
    · change f (u.inv (c.foot z)) + V (c.inv z) = z
      rw [he, Solution.foot, sub_add_cancel]
  · have hc : ContinuousAt (push f V) x.val :=
      (u.forward.comp continuousAt_fst).add (V.continuous.continuousAt.comp continuousAt_snd)
    have ht : Tendsto (fun z => (push f V z,z.2)) (𝓝 x.val) (𝓝 (y,x.val.2)) :=
      hc.prodMk continuousAt_snd
    filter_upwards [hk,ht.eventually c.left,(continuous_fst.tendsto x.val).eventually u.left] with z hz hL hu hK
    obtain ⟨he,hH⟩ := hz.mp hK
    have h₁ : c.inv (push f V z) = z.2 := hL (by simpa [push] using he)
    have h₂ : c.foot (push f V z) = f z.1 := by rw [Solution.foot,h₁]; exact add_sub_cancel_right _ _
    change (c.foot (push f V z),c.inv (push f V z)) ∈ H ∧ (u.inv (c.foot (push f V z)),c.inv (push f V z)) = z
    rw [h₁,h₂,hu]
    exact ⟨hH,rfl⟩

end

end SharpLN.FiberDescent.Degree
