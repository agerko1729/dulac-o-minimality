module

public import SharpLN.MultiCompact
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section

/-!
# Inverse branches of the perturbed equation

An interior zero with injective complex derivative gives
a full inverse branch over the joint parameter space.
-/

namespace SharpLN.Annular.Multiplicity

open Set Filter Function Ray FiberDescent.Degree
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type} [Fintype ι] {F : V ι → V ι} {K : Set (V ι)}

theorem joint_inj (p : Param ι) {x : V ι} (h : ContDiffAt ℂ 1 F x)
    (hi : Injective (fderiv ℂ (shift F p) x)) :
    Injective (fderiv ℂ (joint F) (x,p.2)) := by
  have hf := ((joint_diff (p := (x,p.2)) h).differentiableAt one_ne_zero).hasFDerivAt
  change Injective (fderiv ℂ (joint F) (x,p.2)).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨v,M⟩ hv
  change fderiv ℂ (joint F) (x,p.2) (v,M) = 0 at hv
  have hM : M = 0 := by
    have he := DFunLike.congr_fun (hf.snd.unique (hasFDerivAt_snd (𝕜 := ℂ))) (v,M)
    change (fderiv ℂ (joint F) (x,p.2) (v,M)).2 = M at he
    rw [← he,hv]
    rfl
  subst M
  have hr := hf.fst.comp (f := fun y => (id y,p.2)) x
    ((hasFDerivAt_id (𝕜 := ℂ) x).prodMk (hasFDerivAt_const p.2 x))
  have he := DFunLike.congr_fun (hr.sub_const p.1).fderiv v
  change fderiv ℂ (shift F p) x v = (fderiv ℂ (joint F) (x,p.2) (v,0)).1 at he
  have : v = 0 := hi (by rw [he,hv,map_zero]; rfl)
  exact Prod.ext this rfl

theorem interior_branch (u : K × Mat ι) (hu : u.1.val ∈ interior K)
    (hf : ContDiffAt ℂ 1 F u.1.val) (hi : Injective (fderiv ℂ (shift F (compactMap F K u)) u.1.val)) :
    ∃ b : Branch (compactMap F K) u, b.side = univ := by
  classical
  have hj : Injective (fderiv ℂ (joint F) (raw u)) := joint_inj (compactMap F K u) hf hi
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℂ (joint F) (raw u))
    (LinearMap.ker_eq_bot.mpr hj) (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hj))
  have h : HasStrictFDerivAt (joint F) (e : Param ι →L[ℂ] Param ι) (raw u) :=
    (joint_diff (p := raw u) hf).hasStrictFDerivAt one_ne_zero
  let g := h.localInverse (joint F) e (raw u)
  have htg : Tendsto g (𝓝 (compactMap F K u)) (𝓝 (raw u)) := by
    rw [← show g (compactMap F K u) = raw u from h.localInverse_apply_image]
    exact h.localInverse_continuousAt
  let pick : Param ι → K × Mat ι := fun q =>
    (if hq : (g q).1 ∈ K then ⟨(g q).1,hq⟩ else u.1,(g q).2)
  have hs : ∀ᶠ q in 𝓝 (compactMap F K u), raw (pick q) = g q := by
    filter_upwards [((continuous_fst.tendsto _).comp htg).eventually
      (mem_interior_iff_mem_nhds.mp hu)] with q hq
    change (g q).1 ∈ K at hq
    simp [raw,pick,hq]
  refine ⟨⟨univ,pick,?_,?_,?_⟩,rfl⟩
  · rw [nhdsWithin_univ]
    have ht : Tendsto (raw ∘ pick) (𝓝 (compactMap F K u)) (𝓝 (raw u)) :=
      htg.congr' (hs.mono fun _ hq => hq.symm)
    have h₁ : Tendsto (fun q => (pick q).1) (𝓝 (compactMap F K u)) (𝓝 u.1) :=
      tendsto_subtype_rng.mpr ((continuous_fst.tendsto _).comp ht)
    exact h₁.prodMk_nhds ((continuous_snd.tendsto _).comp ht)
  · rw [nhdsWithin_univ]
    filter_upwards [hs,h.eventually_right_inverse] with q hq he
    exact (congrArg (joint F) hq).trans he
  · filter_upwards [(raw_continuous.tendsto u).eventually h.eventually_left_inverse] with v hv
    change g (compactMap F K v) = raw v at hv
    exact ⟨mem_univ _,by simp [pick,hv,raw]⟩

theorem regular_count (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℂ 1 F x) {p : Param ι}
    (hs : roots F K p ⊆ interior K) (hr : Regular F K p) :
    ∀ᶠ q in 𝓝 p, (roots F K q).Finite ∧ (roots F K q).ncard = (roots F K p).ncard := by
  have h (u : K × Mat ι) (hu : u ∈ compactMap F K ⁻¹' {p}) :
      ∃ b : Branch (compactMap F K) u, b.side = univ := by
    have hx := ((compact_iff u p).mp hu).1
    apply interior_branch u (hs hx) (hf _ hx.1)
    rw [show compactMap F K u = p from hu]
    exact hr _ hx
  filter_upwards [branch_count (proper hK hf) h] with q hq
  refine ⟨?_,by rw [roots_ncard,roots_ncard,hq.2]⟩
  rw [roots_eq]
  exact hq.1.image _

end
end SharpLN.Annular.Multiplicity
