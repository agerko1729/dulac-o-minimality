module

public import SharpLN.LocalSheet
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Increasing the first mobile coordinate inside a projected fiber

After straightening the fiber, each earlier coordinate has
zero derivative in the chosen direction throughout a small ball.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Presentation.LocalSheet

open LN Module Set Filter Function
open scoped Topology

noncomputable section

variable {m n k : ℕ} {S : Set (RealSpace m)} {t : RealSpace m → Submodule ℝ (RealSpace m)}
  {x v : RealSpace m} (c : LocalSheet S t k x) (p : RealSpace m →L[ℝ] RealSpace n)

theorem move (hr : ∀ y ∈ S, finrank ℝ ((t y).map p.toLinearMap) ≤ finrank ℝ ((t x).map p.toLinearMap))
    {j : Fin m} (hv : v ∈ t x) (hp : p v = 0) (hj : v j ≠ 0)
    (hz : ∀ i < j, ∀ y ∈ S, ∀ a ∈ t y, p a = 0 → a i = 0)
    {U : Set (RealSpace k)} (hU : U ∈ 𝓝 c.z) :
    ∃ y ∈ c.u '' U, p y = p x ∧ (∀ i < j, y i = x i) ∧ x j < y j := by
  have hd := c.germ.2.1
  let f := p ∘ c.u
  have hf : ContDiffAt ℝ 1 f c.z := p.contDiff.contDiffAt.comp _ hd
  obtain ⟨g, hg, hgd, hgs, _, he⟩ := RankSlice.straighten hf (c.rank p hr)
  let G := c.u ∘ g
  have hG : G 0 = x := (congrArg c.u hg).trans c.eq
  obtain ⟨w, hw⟩ := c.germ.2.2.symm ▸ hv
  change fderiv ℝ c.u c.z w = v at hw
  have hkw : w ∈ (fderiv ℝ f c.z).ker := by
    change fderiv ℝ (p ∘ c.u) c.z w = 0
    rw [(p.hasFDerivAt.comp _ (hd.differentiableAt one_ne_zero).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, hw, hp]
  have hgt := hg ▸ hgs.continuousAt.tendsto
  have ham : ∀ᶠ a in 𝓝 0, g a ∈ U ∧ G a ∈ S ∧ DifferentiableAt ℝ G a ∧
      fderiv ℝ G a w ∈ t (G a) ∧ p (fderiv ℝ G a w) = 0 := by
    filter_upwards [hgt.eventually hU,hgt.eventually c.model,hgs.eventually (by simp),he] with y hy hu hD hk
    have hv' := (hu.2.1.differentiableAt one_ne_zero).hasFDerivAt.comp y (hD.differentiableAt one_ne_zero).hasFDerivAt
    refine ⟨hy, hu.1, hv'.differentiableAt, ?_, ?_⟩
    · change fderiv ℝ (c.u ∘ g) y w ∈ t (c.u (g y))
      rw [hv'.fderiv, ← hu.2.2]
      exact ⟨_, rfl⟩
    · have h : w ∈ (fderiv ℝ (f ∘ g) y).ker := hk.symm ▸ hkw
      change fderiv ℝ (p ∘ G) y w = 0 at h
      rwa [(p.hasFDerivAt.comp _ hv'.differentiableAt.hasFDerivAt).fderiv] at h
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp ham
  let q : ℝ → RealSpace k := fun s => s • w
  have hq : HasDerivAt q w 0 := by simpa [q] using (hasDerivAt_id (0 : ℝ)).smul_const w
  have hq₀ : q 0 = 0 := zero_smul _ _
  have hG' := (hg.symm ▸ (hd.differentiableAt one_ne_zero).hasFDerivAt).comp 0 hgd
  have hcurve : HasDerivAt (fun s => G (q s) j) (v j) 0 := by
    have h := (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp_hasDerivAt 0
      ((hq₀.symm ▸ hG').comp_hasDerivAt 0 hq)
    rw [hq₀, hg] at h
    change HasDerivAt (fun s => G (q s) j) (fderiv ℝ c.u c.z w j) 0 at h
    rwa [hw] at h
  have hh : ∃ s, q s ∈ Metric.ball 0 r ∧ x j < G (q s) j := by
    by_contra! h'
    have hm : IsLocalMax (fun s => G (q s) j) 0 := by
      filter_upwards [(hq₀ ▸ hq.continuousAt.tendsto).eventually (Metric.ball_mem_nhds _ hr)] with s hs
      simpa [hq₀,hG] using h' s hs
    exact hj (hm.hasDerivAt_eq_zero hcurve)
  obtain ⟨s, hs, hh⟩ := hh
  refine ⟨G (q s), ⟨_, (hb hs).1, rfl⟩, ?_, ?_, hh⟩
  · rw [← hG]
    apply RankSlice.same_line (f := p ∘ G) (convex_ball _ _) (Metric.mem_ball_self hr) hs
    intro y hy
    obtain ⟨_,_,ha,_,hz⟩ := hb hy
    have h := p.hasFDerivAt.comp _ ha.hasFDerivAt
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.fderiv, sub_zero, ContinuousLinearMap.comp_apply, show q s = s • w from rfl, map_smul,
      map_smul, hz, smul_zero]
  · intro i hi
    rw [← hG]
    let L : RealSpace m →L[ℝ] ℝ := ContinuousLinearMap.proj i
    apply RankSlice.same_line (f := L ∘ G) (convex_ball _ _) (Metric.mem_ball_self hr) hs
    intro y hy
    obtain ⟨_,hy,ha,hv,hp⟩ := hb hy
    have h := L.hasFDerivAt.comp _ ha.hasFDerivAt
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.fderiv, sub_zero, ContinuousLinearMap.comp_apply, show q s = s • w from rfl, map_smul,
      map_smul, show L (fderiv ℝ G y w) = 0 from hz _ hi _ hy _ hv hp, smul_zero]

include c in
theorem lex (hr : ∀ y ∈ S, finrank ℝ ((t y).map p.toLinearMap) ≤ finrank ℝ ((t x).map p.toLinearMap))
    (hz : ∀ i, (∀ v ∈ t x, p v = 0 → v i = 0) → ∀ y ∈ S, ∀ v ∈ t y, p v = 0 → v i = 0)
    (h : ∃ v ∈ t x, p v = 0 ∧ v ≠ 0) {V : Set (RealSpace m)} (hV : V ∈ 𝓝 x) :
    ∃ T ∈ 𝓝[S] x, x ∈ T ∧ T ⊆ S ∩ V ∧ IsConnected T ∧
      ∃ y ∈ T, p y = p x ∧ ∃ j, (∀ i < j, y i = x i) ∧ x j < y j := by
  classical
  let I := Finset.univ.filter (fun j : Fin m => ∃ v ∈ t x, p v = 0 ∧ v j ≠ 0)
  have hi : I.Nonempty := by
    obtain ⟨v, hv, hp, hn⟩ := h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hp, hj⟩⟩
  let j := I.min' hi
  obtain ⟨v, hv, hp, hj⟩ := (Finset.mem_filter.mp (I.min'_mem hi)).2
  have hl (i : Fin m) (hij : i < j) (a) (ha : a ∈ t x) (ha' : p a = 0) : a i = 0 := by
    by_contra hn
    exact hij.not_ge (I.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, ha', hn⟩))
  obtain ⟨U, hU, hc, hs⟩ := c.connected_image hV
  obtain ⟨y, hy, he, hli, hgt⟩ := c.move p hr hv hp hj (fun i h => hz i (hl i h)) hU
  exact ⟨c.u '' U, c.back _ hU, ⟨_, mem_of_mem_nhds hU, c.eq⟩, hs, hc, y, hy, he, j, hli, hgt⟩

include c in
/-- A prescribed lexicographic maximum over a boundary fiber
is attained only at an injective, nonsurjective tangent projection. -/
theorem extremum (hr : ∀ y ∈ S, finrank ℝ ((t y).map p.toLinearMap) ≤ finrank ℝ ((t x).map p.toLinearMap))
    (hz : ∀ i, (∀ v ∈ t x, p v = 0 → v i = 0) → ∀ y ∈ S, ∀ v ∈ t y, p v = 0 → v i = 0)
    {B : Set (RealSpace m)} (hc : ∀ T, x ∈ T → T ⊆ S → IsConnected T → T ⊆ B)
    (hb : p '' B ∉ 𝓝 (p x))
    (hm : ∀ y ∈ B, p y = p x → ∀ j, (∀ i < j, y i = x i) → y j ≤ x j) :
    (∀ v ∈ t x, p v = 0 → v = 0) ∧ finrank ℝ ((t x).map p.toLinearMap) < n := by
  constructor
  · intro v hv hp
    by_contra! hn
    obtain ⟨T,_,hx,hs,ht,y,hy,he,j,hl,hg⟩ := c.lex p hr hz ⟨v,hv,hp,hn⟩ univ_mem
    exact hg.not_ge (hm y (hc T hx (hs.trans inter_subset_left) ht hy) he j hl)
  · have hne : (t x).map p.toLinearMap ≠ ⊤ := by
      intro he
      obtain ⟨T,_,hx,hs,ht,hT⟩ := c.opens p he univ_mem
      exact hb (mem_of_superset hT (image_mono (hc T hx (hs.trans inter_subset_left) ht)))
    simpa using Submodule.finrank_lt hne

end

end SharpLN.Presentation.LocalSheet
