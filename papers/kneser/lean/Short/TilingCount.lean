import Short.TilingProper
import Mathlib.Topology.Connected.Clopen

/-! On the connected target plane, the set of points with exactly one
preimage is clopen. Integer labels distinguish different lifts, even
when a lift switches tile at the seam. -/
noncomputable section
namespace Short.Kneser
open Set Filter Function
open scoped Topology

variable {L : ℂ} {F : ℂ → ℂ} {p q : ℂ × ℤ} {y : ℂ}

private def Single (L : ℂ) (F : ℂ → ℂ) : Set ℂ :=
  {y | ∃! p, p ∈ fiber L.re F y}

private theorem lift_near (H : InitialMap L F) (hp : p ∈ fiber L.re F y) :
    ∀ᶠ t in 𝓝 y, ∃ u ∈ fiber L.re F t,
      p.2 - 1 ≤ u.2 ∧ u.2 ≤ p.2 ∧ (p.1.re ≠ L.re → u.2 = p.2) := by
  let J := fun z => F z + (p.2 : ℂ)
  have hd := (H.analytic p.1 (H.pt.tile_subset hp.1)).hasStrictDerivAt.add_const (p.2 : ℂ)
  have hn : ∀ᶠ w in 𝓝 p.1, p.1.re ≠ L.re → L.re < w.re := by
    by_cases h : p.1.re = L.re
    · exact Eventually.of_forall (fun _ h' => (h' h).elim)
    have hh := continuousAt_const.eventually_lt Complex.continuous_re.continuousAt
      (lt_of_le_of_ne hp.1.1 (Ne.symm h))
    exact hh.mono (fun _ h' _ => h')
  let U := {w | foldPoint L.re p.2 w ∈ fiber L.re F (J w) ∧
    (p.1.re ≠ L.re → L.re < w.re)}
  have hU : U ∈ 𝓝 p.1 := (H.fold_mem p.2 hp.1).and hn
  have hh : J '' U ∈ 𝓝 y := by
    rw [← hp.2, ← hd.map_nhds_eq (H.regular hp.1)]
    exact image_mem_map hU
  filter_upwards [hh] with t ht
  obtain ⟨w,hw,rfl⟩ := ht
  refine ⟨foldPoint L.re p.2 w,hw.1,?_⟩
  rcases lt_or_ge w.re L.re with he|he
  · rw [foldPoint,ite_eq_left he]
    exact ⟨le_rfl,sub_le_self _ (by norm_num),fun h => (he.asymm (hw.2 h)).elim⟩
  · rw [foldPoint,ite_eq_right he.not_gt]
    exact ⟨sub_le_self _ (by norm_num),le_rfl,fun _ => rfl⟩

private theorem label_inj (H : InitialMap L F)
    (hp : p ∈ fiber L.re F y) (hq : q ∈ fiber L.re F y)
    (he : p.2 = q.2) : p = q := by
  have hh := hp.2.trans hq.2.symm
  rw [he] at hh
  exact Prod.ext (H.inj (H.pt.tile_subset hp.1) (H.pt.tile_subset hq.1)
    (add_right_cancel hh)) he

private theorem two_near (H : InitialMap L F)
    (hp : p ∈ fiber L.re F y) (hq : q ∈ fiber L.re F y) (hpq : p.2 < q.2) :
    ∀ᶠ t in 𝓝 y, t ∉ Single L F := by
  have hsep : q.1.re = L.re → p.2 < q.2 - 1 := by
    intro he
    by_contra! hn
    have hk : q.2 = p.2 + 1 := by omega
    have h' := hp.2.trans hq.2.symm
    rw [hk,Int.cast_add,Int.cast_one] at h'
    have hh : F p.1 = F (Complex.exp q.1) := by
      rw [(H.seam _ hq.1 he).self_of_nhds]
      linear_combination h'
    have hnorm := congrArg norm (H.inj (H.pt.tile_subset hp.1)
      (H.pt.exp_seam hq.1 he) hh)
    rw [Complex.norm_exp,he] at hnorm
    exact hp.1.2.ne hnorm
  filter_upwards [lift_near H hp,lift_near H hq] with t ht ht'
  obtain ⟨u,hu,_,hul,_⟩ := ht
  obtain ⟨v,hv,hvl,_,hvr⟩ := ht'
  have hdiff : u.2 < v.2 := by
    by_cases h : q.1.re = L.re
    · exact (hul.trans_lt (hsep h)).trans_le hvl
    · rw [hvr h]; exact hul.trans_lt hpq
  rintro ⟨w,_,hw⟩
  exact hdiff.ne (congrArg Prod.snd ((hw u hu).trans (hw v hv).symm))

variable (H : InitialMap L F)
    (hu : Tendsto (fun z => (F z).im) (𝓝[initialRegion L] L) atTop)
    (hs : ∀ z ∈ initialRegion L, F (star z) = star (F z))

include H hu hs in
private theorem single_closed : IsClosed (Single L F) := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨t,htSingle,ht⟩ := mem_closure_iff_seq_limit.mp hy
  choose v hv using fun n => (htSingle n).exists
  obtain ⟨_,_,p,hp,_⟩ := H.extract hu hs ht hv
  refine ⟨p,hp,fun q hq => ?_⟩
  by_contra hn
  have hne : p.2 ≠ q.2 := fun h => hn (label_inj H hp hq h).symm
  have hnear : ∀ᶠ w in 𝓝 y, w ∉ Single L F := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact two_near H hp hq h
    · exact two_near H hq hp h
  obtain ⟨n,hn'⟩ := (ht.eventually hnear).exists
  exact hn' (htSingle n)

include H hu hs in
private theorem single_stay (hp : ∀ q ∈ fiber L.re F y, q = p) {U : Set ℂ}
    (hU : U ∈ 𝓝 p.1) :
    ∀ᶠ t in 𝓝 y, ∀ q ∈ fiber L.re F t, ∃ w ∈ U, q = foldPoint L.re p.2 w := by
  by_contra! hn
  obtain ⟨t,ht,hbad⟩ := exists_seq_forall_of_frequently hn
  choose v hv hnot using hbad
  obtain ⟨φ,_,q,hq,u,ht',he⟩ := H.extract hu hs ht hv
  rw [hp q hq] at ht' he
  obtain ⟨n,hn,he'⟩ := ((ht'.eventually hU).and he).exists
  exact hnot (φ n) _ hn he'

include H hu hs in
private theorem single_open : IsOpen (Single L F) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨p,hp,hp'⟩
  have hd := (H.analytic _ (H.pt.tile_subset hp.1)).hasStrictDerivAt
  let I := hd.localInverse _ _ _ (H.regular hp.1)
  let U := {w | I (F w) = w ∧ foldPoint L.re p.2 w ∈ fiber L.re F (F w + p.2)}
  have hU : U ∈ 𝓝 p.1 :=
    (hd.eventually_left_inverse (H.regular hp.1)).and (H.fold_mem p.2 hp.1)
  filter_upwards [lift_near H hp, single_stay H hu hs hp' hU] with t ht ht'
  obtain ⟨v,hv,_⟩ := ht
  refine ⟨v,hv,?_⟩
  intro w hw
  obtain ⟨z,hz,rfl⟩ := ht' w hw
  obtain ⟨u,hu',rfl⟩ := ht' v hv
  have he : F z = F u := add_right_cancel
    ((hz.2.2.symm.trans hw.2).trans (hv.2.symm.trans hu'.2.2))
  have eq : z = u := hz.1.symm.trans ((congrArg I he).trans hu'.1)
  rw [eq]

include H hs in
private theorem single_real (A : ℝ → ℝ) (ha : IsUnivalentAbel A)
    (hr : ∀ x : ℝ, F x = A x) : (Single L F).Nonempty := by
  let a := L.re
  have hlt : a < Real.exp a := by linarith [Real.add_one_le_exp a]
  have hp : ((a : ℂ), (0 : ℤ)) ∈ fiber L.re F (F a) := by
    refine ⟨H.pt.re.mem_real ⟨le_rfl,hlt⟩,?_⟩
    simp
  refine ⟨F a, ((a : ℂ), (0 : ℤ)),hp,?_⟩
  rintro ⟨z,k⟩ hz
  have hzH : z ∈ initialRegion L := H.pt.tile_subset hz.1
  have he : F z + (k : ℂ) = F a := hz.2
  have hi : (F z).im = 0 := by simpa [hr] using congrArg Complex.im he
  have hstar : star z = z := by
    apply H.inj (star_mem_initialRegion hzH) hzH
    rw [hs _ hzH]
    exact Complex.ext rfl (show -(F z).im = (F z).im by rw [hi,neg_zero])
  have hzre : z = (z.re : ℂ) := by
    have hh := congrArg Complex.im hstar
    change -z.im = z.im at hh
    exact Complex.ext rfl (show z.im = 0 by linarith)
  have hv : A z.re + (k : ℝ) = A a := by
    rw [hzre,hr,hr] at he
    simpa using congrArg Complex.re he
  have hlo : A a ≤ A z.re := ha.strictMono.monotone hz.1.1
  have hhi := ha.strictMono (((le_abs_self z.re).trans
    (Complex.abs_re_le_norm z)).trans_lt hz.1.2)
  change A z.re < A (Real.exp a) at hhi
  rw [ha.abel] at hhi
  have hk : k = 0 := by
    have hl : (-1 : ℝ) < k := by linarith
    have hh : (k : ℝ) ≤ 0 := by linarith
    have hk1 : (-1 : ℤ) < k := by exact_mod_cast hl
    have hk2 : k ≤ 0 := by exact_mod_cast hh
    omega
  exact label_inj H hz hp hk

include H hu hs in
/-- Every point of the complex plane has a unique tile and integer label.
No covering or disjointness assumption is needed. -/
theorem InitialMap.tiling (A : ℝ → ℝ) (ha : IsUnivalentAbel A)
    (hr : ∀ x : ℝ, F x = A x) : Tiling L.re F := by
  have hc : IsClopen (Single L F) := ⟨single_closed H hu hs,single_open H hu hs⟩
  have hall := hc.eq_univ (single_real H hs A ha hr)
  have hy (y : ℂ) : ∃! p, p ∈ fiber L.re F y := by
    change y ∈ Single L F
    rw [hall]
    exact mem_univ _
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

end Short.Kneser
