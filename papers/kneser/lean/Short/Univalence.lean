import Short.UnivalenceLifts
import Short.RegionStatement
import Mathlib.Topology.Connected.Clopen

/-! Without any injectivity premise, prove that the existence of a diverging
holomorphic seam coordinate suffices for the classical Kneser region data. -/
noncomputable section
namespace Short.Kneser
open Set Filter Function
open scoped Topology
variable {L : ℂ} {F : ℂ → ℂ} {p : ℂ × ℤ} {y : ℂ}

private theorem simple_closed (H : EndMap L F) : IsClosed (SimpleValues L F) := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨t,htSingle,ht⟩ := mem_closure_iff_seq_limit.mp hy
  choose v hv hv' using htSingle
  obtain ⟨_,_,p,hp,_⟩ := H.extract ht hv
  have habs : ¬ ∀ᶠ w in 𝓝 y, w ∉ SimpleValues L F := by
    intro h
    obtain ⟨n,hn'⟩ := (ht.eventually h).exists
    exact hn' ⟨v n,hv n,hv' n⟩
  exact ⟨p,hp,fun e => habs (H.critical_near hp e),
    fun q hq => Classical.byContradiction fun e => habs (H.two_near hq hp e)⟩

private theorem simple_stay (H : EndMap L F) (hp : ∀ q ∈ fiber L.re F y, q = p) {U : Set ℂ}
    (hU : U ∈ 𝓝 p.1) :
    ∀ᶠ t in 𝓝 y, ∀ q ∈ fiber L.re F t, ∃ w ∈ U, q = foldPoint L.re p.2 w := by
  by_contra! hn
  obtain ⟨t,ht,hbad⟩ := exists_seq_forall_of_frequently hn
  choose v hv hnot using hbad
  obtain ⟨φ,_,q,hq,u,ht',he⟩ := H.extract ht hv
  rw [hp q hq] at ht' he
  obtain ⟨n,hn,he'⟩ := ((ht'.eventually hU).and he).exists
  exact hnot (φ n) _ hn he'

private theorem simple_open (H : EndMap L F) : IsOpen (SimpleValues L F) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨p,hp,hr,hu⟩
  have hd := (H.analytic _ (H.pt.tile_subset hp.1)).hasStrictDerivAt
  let I := hd.localInverse _ _ _ hr
  let U := {w | I (F w) = w ∧ foldPoint L.re p.2 w ∈ fiber L.re F (F w + p.2) ∧
    deriv F (foldPoint L.re p.2 w).1 ≠ 0}
  have hU : U ∈ 𝓝 p.1 :=
    (hd.eventually_left_inverse hr).and ((H.fold_mem p.2 hp.1).and (H.regular_near hp.1 hr p.2))
  filter_upwards [H.lift_near hp hU, simple_stay H hu hU] with t ht ht'
  obtain ⟨u,hu',hval,hv⟩ := ht
  refine ⟨foldPoint L.re p.2 u,hv,hu'.2.2,?_⟩
  intro w hw
  obtain ⟨z,hz,rfl⟩ := ht' w hw
  have he : F z = F u := add_right_cancel ((hz.2.1.2.symm.trans hw.2).trans hval.symm)
  have eq : z = u := hz.1.symm.trans ((congrArg I he).trans hu'.1)
  rw [eq]

theorem EndMap.tiling (H : EndMap L F) : Tiling L.re F := by
  have hc : IsClopen (SimpleValues L F) := ⟨simple_closed H,simple_open H⟩
  have hall := hc.eq_univ H.simple_nonempty
  have hy (y : ℂ) : ∃! p, p ∈ fiber L.re F y := by
    obtain ⟨p,hp,_,hu⟩ := (show y ∈ SimpleValues L F by rw [hall]; exact mem_univ _)
    exact ⟨p,hp,hu⟩
  refine ⟨H.analytic.mono H.pt.tile_subset, H.seam, ?_,?_⟩
  · rintro ⟨⟨u,hu'⟩,k⟩ ⟨⟨v,hv⟩,l⟩ he
    have hh := (hy (F v + l)).unique
      (show (u,k) ∈ fiber L.re F (F v + l) from ⟨hu',he⟩)
      (show (v,l) ∈ fiber L.re F (F v + l) from ⟨hv,rfl⟩)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    rfl
  · intro y
    obtain ⟨⟨z,k⟩,hz,_⟩ := hy y
    exact ⟨(⟨z,hz.1⟩,k),hz.2⟩

/-- Univalence on the entire initial region follows from the sign of the
divergence at one end. The opposite sign at the other end follows by
reflection. -/
theorem region_of_divergence (pt : IsUpperFixed L)
    (hf : AnalyticOnNhd ℂ F (initialRegion L))
    (hn : F 1 = 0)
    (hr : ∀ x ∈ Icc L.re (Real.exp L.re), (F x).im = 0)
    (he : ∀ z : ℂ, z.re = L.re → ‖z‖ < ‖L‖ → F (Complex.exp z) = F z + 1)
    (hu : Tendsto (fun z => (F z).im) (𝓝[initialRegion L] L) atTop) :
    RegionData L F := by
  let H : EndMap L F := ⟨pt,hf,hr,he,hu⟩
  exact ⟨pt.fixed,pt.pos,pt.lt_pi,hf,H.tiling.inj_region pt,hn,hr,he⟩

end Short.Kneser
