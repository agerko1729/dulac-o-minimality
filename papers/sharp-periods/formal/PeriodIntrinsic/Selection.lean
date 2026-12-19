module

public import PeriodIntrinsic.Field
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-!
# Smooth choices meeting affine constraints on arbitrary loci
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Filter

open scoped Topology Manifold ContDiff

variable {m n : ℕ}

theorem smooth_choice {S : Set (RealSpace m)} {T : RealSpace m → Set (Form n m ℂ)}
    (hc : ∀ x, Convex ℝ (T x)) (he : ∀ x ∈ S, ∃ g : Forms.Field n m,
      ContDiffAt ℝ 1 g x ∧ ∀ᶠ y in 𝓝 x, g y ∈ T y) :
    ∃ g : Forms.Field n m, ∀ x ∈ S, ContDiffAt ℝ 1 g x ∧ g x ∈ T x := by
  classical
  let V := {x : RealSpace m | ∃ g : Forms.Field n m, ContDiffAt ℝ 1 g x ∧ ∀ᶠ y in 𝓝 x, g y ∈ T y}
  have ho : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨g,hg,h⟩
    filter_upwards [hg.eventually (by simp),h.eventually_nhds] with y hy hh
    exact ⟨g,hy,hh⟩
  let U : TopologicalSpace.Opens (RealSpace m) := ⟨V,ho⟩
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let I := 𝓘(ℝ,RealSpace m)
  let J := 𝓘(ℝ,Form n m ℂ)
  have hl : ∀ x : U, ∃ W ∈ 𝓝 x, ∃ g : U → Form n m ℂ,
      ContMDiffOn I J 1 g W ∧ ∀ y ∈ W, g y ∈ T y.val := by
    intro x
    obtain ⟨g,hg,h⟩ := x.property
    let W := {y : U | ContDiffAt ℝ 1 g y.val ∧ g y.val ∈ T y.val}
    refine ⟨W,continuous_subtype_val.continuousAt.eventually ((hg.eventually (by simp)).and h),
      fun y => g y.val,?_,fun _ hy => hy.2⟩
    intro y hy
    exact (hy.1.contMDiffAt.comp y contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local I (fun x : U => hc x.val) hl
  let f : Forms.Field n m := fun x => if h : x ∈ U then g ⟨x,h⟩ else 0
  refine ⟨f,fun x hx => ?_⟩
  have hu : x ∈ U := he x hx
  let j : RealSpace m → U := fun y => if h : y ∈ U then ⟨y,h⟩ else ⟨x,hu⟩
  have hv : (fun y => (j y).val) =ᶠ[𝓝 x] id := by
    filter_upwards [U.isOpen.mem_nhds hu] with y hy
    change y ∈ U at hy
    simp [j,hy]
  have hj' : ContMDiffAt I I ∞ j x :=
    (ContMDiffAt.subtypeVal_comp_iff U j x).mp (contMDiffAt_id.congr_of_eventuallyEq hv)
  have hj : ContMDiffAt I I 1 j x := hj'.of_le (by simp)
  have hw : f =ᶠ[𝓝 x] g ∘ j := by
    filter_upwards [U.isOpen.mem_nhds hu] with y hy
    change y ∈ U at hy
    simp [f,j,hy]
  exact ⟨(g.contMDiff.contMDiffAt.comp x hj).contDiffAt.congr_of_eventuallyEq hw,
    by simpa [f,hu] using hg ⟨x,hu⟩⟩

end SharpPeriods.Intrinsic
