module

public import SharpLN.LocalSheet
public import SharpLN.ExpCrossingTop

@[expose] public section

/-!
# Coordinate charts on rank-one sheets

A `LocalSheet` may have redundant parameters. Straighten its
kernel and restrict to a line transverse to that kernel. Near
the point the line already fills the relative neighborhood.
-/

namespace SharpLN.Triangular

open LN Presentation Set Filter Function Module
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {m k : ℕ} {S : Set (RealSpace m)}
  {t : RealSpace m → Submodule ℝ (RealSpace m)} {x : RealSpace m}

theorem sheet_isolated (c : LocalSheet S t k x) (h : ∀ y ∈ S, t y = ⊥) :
    ∀ᶠ y in 𝓝[S] x, y = x := by
  obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp c.model
  filter_upwards [c.back _ (Metric.ball_mem_nhds c.z hr)] with z hz
  obtain ⟨y,hy,rfl⟩ := hz
  refine Eq.trans ?_ c.eq
  apply RankSlice.same_line (convex_ball _ _) (Metric.mem_ball_self hr) hy
  intro u hu
  obtain ⟨hs,hf,ht⟩ := hm hu
  refine ⟨hf.differentiableAt one_ne_zero, ?_⟩
  have he : fderiv ℝ c.u u (y-c.z) ∈ (fderiv ℝ c.u u).range := ⟨_,rfl⟩
  rw [ht,h _ hs] at he
  exact he

structure CurveChart (S : Set (RealSpace m))
    (t : RealSpace m → Submodule ℝ (RealSpace m)) (i : Fin m) (x : RealSpace m) where
  u : ℝ → RealSpace m
  eq : u (x i) = x
  smooth : ContDiffAt ℝ 1 u (x i)
  forward : ∀ᶠ a in 𝓝 (x i), u a ∈ S ∧ u a i = a
  back : ∀ᶠ y in 𝓝[S] x, u (y i) = y
  velocity : deriv u (x i) ∈ t x

theorem curve_chart (c : LocalSheet S t k x) (i : Fin m)
    (hr : ∀ y ∈ S, finrank ℝ (t y) ≤ finrank ℝ (t x))
    (hs : ∃ v ∈ t x, v i = 1) (hi : ∀ v ∈ t x, v i = 0 → v = 0) :
    Nonempty (CurveChart S t i x) := by
  let A := fderiv ℝ c.u c.z
  let p : RealSpace m →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let r := p.comp A
  obtain ⟨v,hv,hv'⟩ := hs
  obtain ⟨w,hw⟩ := c.germ.2.2.symm ▸ hv
  change A w = v at hw
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  have hrL (s : ℝ) : r (L s) = s := by
    change r (s • w) = s
    rw [map_smul,show r w = 1 from (congrArg p hw).trans hv',smul_eq_mul,mul_one]
  have hA (y : RealSpace k) : A (L (r y) - y) = 0 := by
    apply hi _ (c.germ.2.2 ▸ (show A (L (r y) - y) ∈ A.range from ⟨_,rfl⟩))
    change r (L (r y) - y) = 0
    rw [map_sub,hrL,sub_self]
  have hd := c.germ.2.1
  have hr' : ∀ᶠ y in 𝓝 c.z, finrank ℝ (fderiv ℝ c.u y).range ≤ finrank ℝ A.range := by
    filter_upwards [c.model] with y hy
    rw [hy.2.2,show A.range = t x from c.germ.2.2]
    exact hr _ hy.1
  obtain ⟨g,hg,hgd,hgs,hgb,hker⟩ := RankSlice.straighten hd hr'
  let F := c.u ∘ g
  have hF : F 0 = x := (congrArg c.u hg).trans c.eq
  have hFs : ContDiffAt ℝ 1 F 0 := (hg.symm ▸ hd).comp 0 hgs
  have hFd : HasFDerivAt F A 0 := by
    have ht : HasFDerivAt c.u A (g 0) := by rw [hg]; exact (hd.differentiableAt one_ne_zero).hasFDerivAt
    exact ht.comp 0 hgd
  have hflat : ∀ᶠ y in 𝓝 (0 : RealSpace k), F (L (r y)) = F y := by
    obtain ⟨b,hb,hm⟩ := Metric.mem_nhds_iff.mp (hker.and (hFs.eventually (by simp)))
    have hu := Metric.ball_mem_nhds (0 : RealSpace k) hb
    filter_upwards [hu,(L.comp r).continuous.continuousAt (by rwa [map_zero])] with y hy hz
    refine RankSlice.same_line (convex_ball _ _) hy hz fun z ht => ?_
    refine ⟨(hm ht).2.differentiableAt one_ne_zero,?_⟩
    change L (r y) - y ∈ (fderiv ℝ (c.u ∘ g) z).ker
    rw [(hm ht).1]
    exact hA y
  let B := F ∘ L
  have hB : B 0 = x := (congrArg F (map_zero L)).trans hF
  have hBs : ContDiffAt ℝ 1 B 0 := ((map_zero L).symm ▸ hFs).comp 0 L.contDiff.contDiffAt
  have hBd : HasFDerivAt B (A.comp L) 0 := ((map_zero L).symm ▸ hFd).comp 0 L.hasFDerivAt
  let q := p ∘ B
  let e := ContinuousLinearEquiv.refl ℝ ℝ
  have hq : q 0 = x i := congrArg p hB
  have hqs : ContDiffAt ℝ 1 q 0 := p.contDiff.contDiffAt.comp 0 hBs
  have hqd : HasFDerivAt q (e : ℝ →L[ℝ] ℝ) 0 := by
    have hh : p.comp (A.comp L) = (e : ℝ →L[ℝ] ℝ) := DFunLike.ext _ _ hrL
    exact hh ▸ p.hasFDerivAt.comp 0 hBd
  let l := hqs.localInverse hqd one_ne_zero
  have hq' := hqs.hasStrictFDerivAt' hqd one_ne_zero
  have hl : l (x i) = 0 := hq ▸ hq'.localInverse_apply_image
  have hls : ContDiffAt ℝ 1 l (x i) := hq ▸ hqs.to_localInverse hqd one_ne_zero
  let u := B ∘ l
  refine ⟨⟨u,(congrArg B hl).trans hB,(hl.symm ▸ hBs).comp _ hls,?_,?_,?_⟩⟩
  · have ht : Tendsto (g ∘ L ∘ l) (𝓝 (x i)) (𝓝 c.z) :=
      (hg ▸ hgs.continuousAt.tendsto).comp
        (((map_zero L) ▸ L.continuous.continuousAt.tendsto).comp (hl ▸ hls.continuousAt.tendsto))
    have hh : ∀ᶠ a in 𝓝 (x i), q (l a) = a := hq ▸ hq'.eventually_right_inverse
    filter_upwards [ht.eventually c.model,hh] with a ha hh
    exact ⟨ha.1,hh⟩
  · have ht : Tendsto r (𝓝 0) (𝓝 0) := (map_zero r) ▸ r.continuous.continuousAt.tendsto
    have he : ∀ᶠ y in 𝓝 (0 : RealSpace k), u (F y i) = F y := by
      filter_upwards [hflat,ht.eventually hq'.eventually_left_inverse] with y hy hh
      rw [← hy]
      exact congrArg B hh
    filter_upwards [c.back _ (hgb _ he)] with y hy
    obtain ⟨_,⟨a,ha,rfl⟩,rfl⟩ := hy
    exact ha
  · have hh := ((hl.symm ▸ hBd).comp_hasDerivAt (x i)
      (hls.differentiableAt one_ne_zero).hasDerivAt).deriv
    change deriv (B ∘ l) (x i) ∈ t x
    rw [hh,← c.germ.2.2]
    exact ⟨_,rfl⟩

end
end SharpLN.Triangular
