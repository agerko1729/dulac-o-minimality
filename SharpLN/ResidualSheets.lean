module

public import SharpLN.ProjectedSlice
public import SharpLN.ResidualModels

@[expose] public section

/-!
# A local sheet for the zero set of a modeled residual (§6)
-/

namespace SharpLN.Presentation.RankSlice

open LN Module Set Function Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : RealSpace n → F} {a : RealSpace n}

theorem Model.fiber (d : Model f a) (hf : ContDiffAt ℝ 1 f a) (h₀ : f a = 0) :
    Nonempty (LocalSheet {x | f x = 0} (fun x => (fderiv ℝ f x).ker) n a) := by
  let A := fderiv ℝ f a
  obtain ⟨B,hb⟩ := partial_inverse A
  let Q := ContinuousLinearMap.id ℝ (RealSpace n) - B.comp A
  have hQ (x) : A (Q x) = 0 := by
    change A (x-B (A x)) = 0
    rw [map_sub,hb,sub_self]
  have hQ' (x) (hx : A x = 0) : Q x = x := by
    change x-B (A x) = x
    rw [hx,map_zero,sub_zero]
  obtain ⟨g,hg₀,hg,hi,hs,he⟩ := straighten_projected hf h₀ B hb
  let P := A.comp B
  let u := g ∘ Q
  have hu₀ : u 0 = a := by simp [u,hg₀]
  have hu : ContDiffAt ℝ 1 u 0 :=
    (show ContDiffAt ℝ 1 g (Q 0) by rwa [map_zero]).comp 0 Q.contDiff.contDiffAt
  have ht : Tendsto Q (𝓝 0) (𝓝 0) := by simpa using Q.continuous.tendsto 0
  have hz' : P ∘ (f ∘ g) =ᶠ[𝓝 0] A := he
  have hz : f ∘ u =ᶠ[𝓝 0] fun _ => 0 := d.along hf h₀ B hb hu hu₀ (by
    filter_upwards [ht.eventually he] with x hx
    exact hx.trans (hQ x))
  refine ⟨⟨u,0,hu₀,?_,?_⟩⟩
  · intro V hV
    have hv := hi _ (inter_mem hV he)
    filter_upwards [nhdsWithin_le_nhds hv,self_mem_nhdsWithin] with x hx hx'
    obtain ⟨y,⟨hy,he⟩,rfl⟩ := hx
    have hh : A y = 0 := by
      change f (g y) = 0 at hx'
      exact he.symm.trans (by simp [hx'])
    exact ⟨y,hy,congrArg g (hQ' y hh)⟩
  · have ht' := hu₀ ▸ hu.continuousAt.tendsto
    filter_upwards [hu.eventually (by simp),ht.eventually (hg.eventually (by simp)),
      ht'.eventually (hf.eventually (by simp)),hz.eventuallyEq_nhds,ht.eventually hs,
      ht.eventually hz'.eventuallyEq_nhds] with x hu hg hf hzero hsur heq
    have hd := (hg.differentiableAt one_ne_zero).hasFDerivAt
    have hd' := (hf.differentiableAt one_ne_zero).hasFDerivAt
    have ht := hd.comp x Q.hasFDerivAt
    have hz₁ := (hd'.comp x (hu.differentiableAt one_ne_zero).hasFDerivAt).unique
      ((hasFDerivAt_const (0 : F) x).congr_of_eventuallyEq hzero)
    have hz₂ := (P.hasFDerivAt.comp (Q x) (hd'.comp (Q x) hd)).unique
      (A.hasFDerivAt.congr_of_eventuallyEq heq)
    refine ⟨hzero.self_of_nhds,hu,le_antisymm ?_ ?_⟩
    · rintro v ⟨y,rfl⟩
      exact DFunLike.congr_fun hz₁ y
    · intro v hv
      obtain ⟨y,hy⟩ := hsur v
      have he : A y = 0 := by
        have hh : P (fderiv ℝ f (u x) (fderiv ℝ g (Q x) y)) = A y := DFunLike.congr_fun hz₂ y
        change fderiv ℝ f (u x) v = 0 at hv
        rw [hy,hv,map_zero] at hh
        exact hh.symm
      refine ⟨y,?_⟩
      change fderiv ℝ (g ∘ Q) x y = v
      rw [ht.fderiv,ContinuousLinearMap.comp_apply,hQ' y he]
      exact hy

end

end SharpLN.Presentation.RankSlice
