module

public import SharpLN.ConeFamily
public import Mathlib.Topology.Instances.Matrix

/-!
# The inverse chart and the sign of a closed cone

Two choices of the inverse chart on the top piece agree
near every common point. This makes the determinant sign
locally constant, including on closed faces.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree

open Set Filter Function Module
open scoped Topology

noncomputable section

variable {I X E : Type*} [DecidableEq I] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {age : I → ℕ} {n : ℕ}
  {g : X → E} {d : Finset I → Finset I → E} {l : E →L[ℝ] ℝ} {H : I → X → ℝ}

namespace Track

abbrev size (w : Track age H) := w.1.1
abbrev word (w : Track age H) := w.1.2
abbrev x (w : Track age H) := w.2.val.1
abbrev t (w : Track age H) := w.2.val.2

omit [TopologicalSpace X] in
theorem mem (w : Track age H) : w.x ∈ w.word.closed H := w.2.prop.1

omit [TopologicalSpace X] in
theorem nn (w : Track age H) : 0 ≤ w.t := w.2.prop.2

def make (u : Word age n) (x : X) (t : Params n) (hx : x ∈ u.closed H) (ht : 0 ≤ t) : Track age H :=
  ⟨⟨n,u⟩,⟨(x,t),hx,ht⟩⟩

end Track

omit [NormedSpace ℝ E] in
theorem TargetChart.agree {x : X} (c : TargetChart g x) :
    ∀ᶠ z in 𝓝 x, ∀ q : TargetChart g z, q.inv =ᶠ[𝓝 (g z)] c.inv := by
  filter_upwards [eventually_eventually_nhds.mpr c.left] with z hz q
  filter_upwards [q.right,q.tendsto.eventually hz] with y hy he
  exact (hy ▸ he).symm

theorem Branch.sigma {J Y : Type*} {T : J → Type*} [∀ i, TopologicalSpace (T i)] [TopologicalSpace Y]
    {f : Sigma T → Y} (j : J) (x : T j) (c : Branch (fun z => f ⟨j,z⟩) x) :
    ∃ b : Branch f ⟨j,x⟩, b.side = c.side := by
  refine ⟨⟨c.side,fun z => ⟨j,c.inv z⟩,(continuous_sigmaMk.tendsto x).comp c.tendsto,c.right,?_⟩,rfl⟩
  rw [Sigma.nhds_mk,eventually_map]
  exact c.left.mono fun z h => ⟨h.1,congrArg (Sigma.mk j) h.2⟩

namespace Arrangement

variable (a : Arrangement g age H d l)

theorem weight_near (u : Word age n) {x : X} (hx : x ∈ u.closed H) :
    ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ u.closed H,
      weight (fderiv ℝ (a.localCuts u z hz) (g z)) (u.rays d) =
        weight (fderiv ℝ (a.localCuts u x hx) (g x)) (u.rays d) := by
  let F := a.localCuts u x hx
  have hf : ContinuousAt (fderiv ℝ F) (g x) := (a.cuts_smooth u hx).continuousAt_fderiv one_ne_zero
  have hc : ContinuousAt (fun y => cutMatrix (fderiv ℝ F y) (u.rays d)) (g x) :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun _ =>
      (continuous_apply i).continuousAt.comp (hf.clm_apply continuousAt_const)
  have hd : ContinuousAt (fun y => (cutMatrix (fderiv ℝ F y) (u.rays d)).det) (g x) :=
    continuous_id.matrix_det.continuousAt.comp hc
  let c := a.chart x (u.to_root H hx)
  have h := polarity_near hd (nonzero _ _ (a.transverse _ _ _ _ hx))
  filter_upwards [c.forward.tendsto.eventually h,c.agree] with z he hchart hz
  have hh : a.localCuts u z hz =ᶠ[𝓝 (g z)] F := (hchart _).mono fun _ h => congrArg (u.cuts H) h
  rw [hh.fderiv_eq,weight,weight,he]

theorem mark_near (w : Track age H) : ∀ᶠ z in 𝓝 w, a.mark z = a.mark w := by
  rcases w with ⟨i,p⟩
  rw [Sigma.nhds_mk,eventually_map]
  have h := a.weight_near i.2 p.prop.1
  exact ((continuous_subtype_val.fst.tendsto p).eventually h).mono (fun q hq => hq q.prop.1)

def residual (w : Track age H) : Set (E × Params w.size) :=
  {u | 0 ≤ u.2 ∧ ∀ i, age i ≤ w.size → i ∉ w.word.active w.size →
    0 ≤ w.word.signed H i ((a.chart w.x (w.word.to_root H w.mem)).inv u.1)}

structure Model (w : Track age H) (y : E) where
  eq : a.imagePoint w = y
  sol : Solution (a.localCuts w.word w.x w.mem) (w.word.rays d) y w.t
  branch : Branch a.imagePoint w
  side : branch.side = {z | (sol.foot z,sol.inv z) ∈ a.residual w}

theorem makeModel [FiniteDimensional ℝ E] (w : Track age H) {y : E} (he : a.imagePoint w = y) :
    Nonempty (a.Model w y) := by
  subst y
  let u := w.word
  let c := a.chart w.x (u.to_root H w.mem)
  have hc : c.inv (g w.x) = w.x := c.left.self_of_nhds
  have hp : a.imagePoint w - u.rays d w.t = g w.x := add_sub_cancel_right _ _
  let F := a.localCuts u w.x w.mem
  obtain ⟨s⟩ := solve (A := F) (V := u.rays d) (y := a.imagePoint w) (t := w.t)
    (by rw [hp]; exact a.cuts_smooth _ w.mem) (by rw [hp]; exact (congrArg (u.cuts H) hc).trans w.mem.1)
    (by rw [hp]; exact a.transverse _ _ _ _ w.mem)
  have hK : ∀ᶠ z in 𝓝 w.2.val, z ∈ u.domain H ↔ F (g z.1) = 0 ∧ (g z.1,z.2) ∈ a.residual w := by
    filter_upwards [(continuous_fst.tendsto w.2.val).eventually c.left] with z hz
    change z.1 ∈ u.closed H ∧ 0 ≤ z.2 ↔ u.cuts H (c.inv (g z.1)) = 0 ∧ 0 ≤ z.2 ∧
      ∀ i, age i ≤ w.size → i ∉ u.active w.size → 0 ≤ u.signed H i (c.inv (g z.1))
    rw [hz]
    constructor
    · exact fun h => ⟨h.1.1,h.2,fun i hi _ => h.1.2 i hi⟩
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨⟨h₁,fun i hi => ?_⟩,h₂⟩
      by_cases he : i ∈ u.active w.size
      · exact ((u.signed_zero H _ _).mpr ((u.cuts_zero H _).mp h₁ _ he)).ge
      · exact h₃ i hi he
  obtain ⟨b,hb⟩ := s.branch (x := w.2) c (a.residual w) hK
  obtain ⟨b',hb'⟩ := Branch.sigma (f := a.imagePoint) w.1 w.2 b
  exact ⟨⟨rfl,s,b',hb'.trans hb⟩⟩

namespace Model

variable {a} {w : Track age H} {y : E} (c : a.Model w y)

include c in
theorem center : y - w.word.rays d w.t = g w.x := by rw [← c.eq]; exact add_sub_cancel_right _ _

def base (z : E) := (a.chart w.x (w.word.to_root H w.mem)).inv (c.sol.foot z)

theorem drift : Tendsto c.base (𝓝 y) (𝓝 w.x) := by
  have ht := c.sol.foot_smooth.continuousAt.tendsto
  rw [c.sol.foot_eq,c.center] at ht
  exact (a.chart _ _).tendsto.comp ht

theorem correct : ∀ᶠ z in 𝓝 y, w.word.cuts H (c.base z) = 0 ∧
    g (c.base z) + w.word.rays d (c.sol.inv z) = z := by
  have ht := c.sol.foot_smooth.continuousAt.tendsto
  rw [c.sol.foot_eq,c.center] at ht
  filter_upwards [c.sol.right,ht.eventually (a.chart w.x (w.word.to_root H w.mem)).right] with z h₁ h₂
  exact ⟨h₁,by unfold base; rw [h₂,Solution.foot,sub_add_cancel]⟩

theorem allowed (z : E) : z ∈ c.branch.side ↔ 0 ≤ c.sol.inv z ∧
    ∀ i, age i ≤ w.size → i ∉ w.word.active w.size → 0 ≤ w.word.signed H i (c.base z) := by
  rw [c.side]
  rfl

end Model

end Arrangement

end

end SharpLN.FiberDescent.Degree
