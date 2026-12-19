module

public import PeriodCycles.Null
public import PeriodCycles.Minors
public import SharpLN.SmoothCritical
public import SharpLN.SmoothKernelChart
public import SharpLN.PolynomialPatches
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-!
# Generic analyticity of semialgebraic simplex maps

Almost every source point avoids the critical projections of
all regular graph patches. A linear right inverse at the
point gives an analytic local section of a patch. Since the
relation is a graph, the section recovers the original map.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Filter Function SharpLN.SmoothSA Boxes Volumes
open scoped Topology ContDiff

variable {n m d : ℕ}

theorem regular_projection_ae (P : Patch m d) (L : RealSpace m →L[ℝ] RealSpace n) :
    ∀ᵐ y ∂volume, ∀ x ∈ P.source, L x = y → Surjective (L.comp (P.plane x).subtypeL) := by
  have ha := SharpLN.Delineation.smoothCover
  have hq := SharpLN.Delineation.eliminate.qe
  have he (i : Fin n) := ae_avoid ((P.missing_sa L i hq).image_exprs hq (exprs_linear L))
    (P.missing_projection L i ha hq)
  filter_upwards [eventually_all.mpr he] with y hy x hx hxy
  have hv (i : Fin n) : ∃ v ∈ P.plane x, L v = Pi.single i 1 := by
    by_contra hn
    exact hy i ⟨x,⟨hx,hn⟩,hxy⟩
  choose v hv hv' using hv
  intro w
  refine ⟨⟨∑ i, w i • v i,Submodule.sum_mem _ fun i _ => (P.plane x).smul_mem _ (hv i)⟩,?_⟩
  change L (∑ i, w i • v i) = _
  simp only [map_sum,map_smul,hv',← Pi.single_smul,smul_eq_mul,mul_one,Finset.univ_sum_single]

theorem local_section (P : Patch m d) (L : RealSpace m →L[ℝ] RealSpace n)
    {x : RealSpace m} (hx : x ∈ P.source) (hr : Surjective (L.comp (P.plane x).subtypeL)) :
    ∃ u : RealSpace n → RealSpace m, ContDiffAt ℝ ω u (L x) ∧ u (L x) = x ∧
      ∀ᶠ y in 𝓝 (L x), u y ∈ P.source ∧ L (u y) = y := by
  obtain ⟨k,B,g,hg,hd,hm,_,ht⟩ := P.kernel_chart hx
  let A := L.comp (fderiv ℝ g 0)
  have hA : Surjective A := by
    intro y
    obtain ⟨v,hv⟩ := hr y
    refine ⟨B v.val,?_⟩
    change L (fderiv ℝ g 0 (B v.val)) = y
    rw [ht v.val v.property]
    exact hv
  obtain ⟨r,hr⟩ := A.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hA)
  let J := LinearMap.toContinuousLinearMap r
  let F := L ∘ (g ∘ J)
  let e := ContinuousLinearEquiv.refl ℝ (RealSpace n)
  have hJ : J 0 = 0 := map_zero _
  have hc := (hJ.symm ▸ hd).comp 0 J.contDiff.contDiffAt
  have hF : ContDiffAt ℝ ω F 0 := L.contDiff.contDiffAt.comp 0 hc
  have he : F 0 = L x := by simp [F,hg]
  have hD : HasFDerivAt F (e : RealSpace n →L[ℝ] RealSpace n) 0 := by
    have h := L.hasFDerivAt.comp 0
      (((hJ.symm ▸ hd).differentiableAt (by simp)).hasFDerivAt.comp 0 J.hasFDerivAt)
    rw [hJ] at h
    have heq : L.comp ((fderiv ℝ g 0).comp J) = e.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      exact fun v => DFunLike.congr_fun hr v
    rwa [heq] at h
  let V := hF.localInverse hD (by simp)
  have hV : ContDiffAt ℝ ω V (L x) := he ▸ hF.to_localInverse hD (by simp)
  have h₀ : V (L x) = 0 := he ▸ hF.localInverse_apply_image hD (by simp)
  let u := (g ∘ J) ∘ V
  have hu : ContDiffAt ℝ ω u (L x) := (h₀.symm ▸ hc).comp (L x) hV
  refine ⟨u,hu,by simp [u,h₀,hg],?_⟩
  have hv := (hF.hasStrictFDerivAt' hD (by simp)).eventually_right_inverse
  rw [he] at hv
  have hm' := (hJ ▸ J.continuous.tendsto 0).eventually hm
  filter_upwards [(h₀ ▸ hV.continuousAt.tendsto).eventually hm',hv] with y hy he
  exact ⟨hy,he⟩

/-- The map is real analytic in a full ambient neighborhood
of almost every point of its semialgebraic domain. -/
theorem analytic_ae {S : Set (RealSpace n)} {g : RealSpace n → RealSpace m}
    (h : Signs (mapGraph S g) d) : ∀ᵐ x ∂volume, x ∈ S → ContDiffAt ℝ ω g x := by
  have hs : SA (· ∈ mapGraph S g) := ⟨d,Tests.budget h⟩
  obtain ⟨D,N,P,hP⟩ := hs.patches SharpLN.Delineation.smoothCover
  let A := rows (Fin.castAdd m : Fin n → Fin (n+m))
  let B := rows (Fin.natAdd n : Fin m → Fin (n+m))
  have he (z : RealSpace (n+m)) : B z = suffix z := funext fun i => (suffix_apply z i).symm
  filter_upwards [eventually_all.mpr (fun i => regular_projection_ae (P i) A)] with x hx hm
  let z := Fin.append x (g x)
  have hz : z ∈ mapGraph S g := mem_mapGraph.mpr ⟨hm,rfl⟩
  have hA : A z = x := initial_append _ _
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hP ▸ hz)
  obtain ⟨u,hu,_,ht⟩ := local_section (P i) A hi (hx i z hi hA)
  rw [hA] at hu ht
  apply (B.contDiff.contDiffAt.comp x hu).congr_of_eventuallyEq
  filter_upwards [ht] with y hy
  have hv : u y ∈ mapGraph S g := hP.symm ▸ mem_iUnion_of_mem i hy.1
  exact (congrArg g hy.2.symm).trans (hv.2.symm.trans (he _).symm)


end SharpPeriods.Cycles
