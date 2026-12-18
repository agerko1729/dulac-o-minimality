module
public import LeafQuestion
public import Speissegger.Answer.TimeEnds
public import DulacOmin.Cone
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # An ordinate cannot oscillate at a finite limiting abscissa

If two late ordinate values straddle a level, arbitrarily late crossings
of that level occur. A nonzero analytic slice would permit at most one
crossing on a tail. Hence every intermediate slice would vanish identically.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Leaf
open Question
set_option autoImplicit false

variable {I : Set ℝ} {l : Filter ℝ} {x y : ℝ → ℝ}

theorem nonzero_sign (hi : IsPreconnected I) (hc : ContinuousOn x I)
    (hn : ∀ t ∈ I, x t ≠ 0) : (∀ t ∈ I, 0 < x t) ∨ (∀ t ∈ I, x t < 0) := by
  by_cases hp : ∀ t ∈ I, 0 < x t
  · exact .inl hp
  push Not at hp
  obtain ⟨t,ht,hp⟩ := hp
  right
  intro u hu
  by_contra! h
  obtain ⟨v,hv,he⟩ := (hi.image x hc).ordConnected.out
    ⟨t,ht,rfl⟩ ⟨u,hu,rfl⟩ (show 0 ∈ Icc (x t) (x u) from ⟨hp,h⟩)
  exact hn v hv he

theorem eventually_different (he : Endpoint I l) (hx : InjOn x I) (a : ℝ) :
    ∀ᶠ t in l, x t ≠ a := by
  by_cases h : ∃ t ∈ I, x t = a
  · obtain ⟨t,ht,et⟩ := h
    obtain ⟨V,_,hv,hV⟩ := he.avoids _ ht
    filter_upwards [he.inside,hV] with u hu hv' e
    exact hv' (hx hu ht (e.trans et.symm) ▸ hv)
  exact eventually_of_mem he.inside fun t ht heq => h ⟨t,ht,heq⟩

lemma crossings (he : Endpoint I l) (hy : ContinuousOn y I) {c : ℝ}
    (hl : ∃ᶠ t in l, y t < c) (hu : ∃ᶠ t in l, c < y t) :
    ∃ᶠ t in l, y t = c := by
  intro h
  obtain ⟨V,hV,hsub,hpre⟩ := he.basis _ h
  obtain ⟨t,ht,ht'⟩ := (hl.and_eventually hV).exists
  obtain ⟨u,hu,hu'⟩ := (hu.and_eventually hV).exists
  obtain ⟨v,hv,heq⟩ := (hpre.image y (hy.mono fun _ hw => (hsub hw).2)).ordConnected.out
    ⟨t,ht',rfl⟩ ⟨u,hu',rfl⟩ (show c ∈ Icc (y t) (y u) from ⟨ht.le,hu.le⟩)
  exact (hsub hv).1 heq

lemma not_positive_crossings (he : Endpoint I l) {V : Set ℝ} (hv : V ∈ l) (hs : V ⊆ I)
    (hpre : IsPreconnected V) (hc : ContinuousOn y V) (hf : ∃ᶠ t in l, y t = 0)
    (hd : ∀ t ∈ V, y t = 0 → ∃ d, 0 < d ∧ HasDerivAt y d t) : False := by
  obtain ⟨t,ht,hv'⟩ := (hf.and_eventually hv).exists
  obtain ⟨N,_,htN,hN⟩ := he.avoids t (hs hv')
  obtain ⟨u,hu,hu',hun⟩ := (hf.and_eventually (inter_mem hv hN)).exists
  have hn : t ≠ u := fun heq => hun (heq ▸ htN)
  have once (a b : ℝ) (ha : a ∈ V) (hb : b ∈ V) (ea : y a = 0) (eb : y b = 0)
      (hab : a < b) : False := by
    have hi := hpre.ordConnected.out ha hb
    have hp := DulacOmin.Cone.positive_after hab (hc.mono hi) (fun s h => hd s (hi h)) ea.ge
    exact hp.ne' eb
  rcases lt_or_gt_of_ne hn with h | h
  · exact once t u hv' hu' ht hu h
  exact once u t hu' hv' hu ht h

variable {Q : Plane → ℝ} {s : ℝ → ℝ} {a : ℝ}

theorem vanishing_slice (he : Endpoint I l) (hx : ContinuousOn x I)
    (hj : InjOn x I) (ht : Tendsto x l (𝓝 a)) (hQ : AnalyticOnNhd ℝ Q univ)
    (hd : ∀ t ∈ I, HasDerivAt y (s t * Q (x t,y t)) t) (hp : ∀ t ∈ I, 0 < s t)
    {c : ℝ} (hcross : ∃ᶠ t in l, y t = c) : ∀ v, Q (v,c) = 0 := by
  let q := fun v : ℝ => Q (v,c)
  have ha : AnalyticOnNhd ℝ q univ :=
    fun v _ => (hQ _ (mem_univ _)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  rcases (ha a (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact fun v => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ a) h (mem_univ v)
  have hv : ∀ᶠ t in l, q (x t) ≠ 0 := by
    filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp h),
      eventually_different he hj a] with t ht' hn
    exact ht' hn
  obtain ⟨V,hV,hs,hpre⟩ := he.basis _ hv
  have hi : V ⊆ I := fun _ h => (hs h).2
  have hc := ha.continuousOn.comp (hx.mono hi) (mapsTo_univ x V)
  have hy : ContinuousOn y V := fun t h => (hd _ (hi h)).continuousAt.continuousWithinAt
  exfalso
  rcases nonzero_sign hpre hc (fun t h => (hs h).1) with pos | neg
  · apply not_positive_crossings (y := fun t => y t-c) he hV hi hpre
      (hy.sub continuousOn_const) (hcross.mono fun t h => sub_eq_zero.mpr h)
    intro t h hz
    refine ⟨_,?_,(hd _ (hi h)).sub_const c⟩
    rw [sub_eq_zero.mp hz]
    exact mul_pos (hp _ (hi h)) (pos t h)
  apply not_positive_crossings (y := fun t => c-y t) he hV hi hpre
    (continuousOn_const.sub hy) (hcross.mono fun t h => sub_eq_zero.mpr h.symm)
  intro t h hz
  refine ⟨_,?_,HasDerivAt.const_sub c (hd _ (hi h))⟩
  rw [← sub_eq_zero.mp hz]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (hp _ (hi h)) (neg t h))

theorem no_oscillation (he : Endpoint I l) (ho : I.OrdConnected)
    (hx : ContinuousOn x I) (hj : InjOn x I) (ht : Tendsto x l (𝓝 a))
    (hQ : AnalyticOnNhd ℝ Q univ)
    (hd : ∀ t ∈ I, HasDerivAt y (s t * Q (x t,y t)) t) (hp : ∀ t ∈ I, 0 < s t)
    {u v : ℝ} (huv : u < v) (hlo : ∃ᶠ t in l, y t ≤ u) (hhi : ∃ᶠ t in l, v ≤ y t) :
    False := by
  have hy : ContinuousOn y I := fun t h => (hd _ h).continuousAt.continuousWithinAt
  have hz (w c : ℝ) (h : c ∈ Ioo u v) : Q (w,c) = 0 :=
    vanishing_slice he hx hj ht hQ hd hp (crossings he hy
      (hlo.mono fun _ h' => h'.trans_lt h.1) (hhi.mono fun _ h' => h.2.trans_le h')) w
  obtain ⟨m,hm,hm'⟩ := exists_between huv
  have hall (w k : ℝ) : Q (w,k) = 0 := by
    have ha : AnalyticOnNhd ℝ (fun c : ℝ => Q (w,c)) univ :=
      fun c _ => (hQ _ (mem_univ _)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ m) (eventually_of_mem (Ioo_mem_nhds hm hm') (hz w)) (mem_univ k)
  have hdiff : DifferentiableOn ℝ y (interior I) :=
    fun t h => (hd _ (interior_subset h)).differentiableAt.differentiableWithinAt
  have hzero (t : ℝ) (h : t ∈ interior I) : deriv y t = 0 := by
    rw [(hd _ (interior_subset h)).deriv,hall,mul_zero]
  have hm₁ := monotoneOn_of_deriv_nonneg ho.convex hy hdiff (fun t h => (hzero t h).ge)
  have hm₂ := antitoneOn_of_deriv_nonpos ho.convex hy hdiff (fun t h => (hzero t h).le)
  obtain ⟨t,hl,ht'⟩ := (hlo.and_eventually he.inside).exists
  obtain ⟨r,hr,hr'⟩ := (hhi.and_eventually he.inside).exists
  have hg : y t < y r := (hl.trans_lt huv).trans_le hr
  rcases le_total t r with h | h
  · exact hg.not_ge (hm₂ ht' hr' h)
  exact hg.not_ge (hm₁ hr' ht' h)

theorem ordinate_limit (he : Endpoint I l) (ho : I.OrdConnected)
    (hx : ContinuousOn x I) (hj : InjOn x I) (ht : Tendsto x l (𝓝 a))
    (hQ : AnalyticOnNhd ℝ Q univ) (hd : ∀ t ∈ I, HasDerivAt y (s t * Q (x t,y t)) t)
    (hp : ∀ t ∈ I, 0 < s t) {b : ℝ} (hb : MapClusterPt b l y) : Tendsto y l (𝓝 b) := by
  refine tendsto_order.mpr ⟨fun u hu => ?_,fun v hv => ?_⟩
  · obtain ⟨m,hm,hm'⟩ := exists_between hu
    by_contra h
    apply no_oscillation he ho hx hj ht hQ hd hp hm
    · exact (not_eventually.mp h).mono fun t h' => le_of_not_gt h'
    exact (hb.frequently (lt_mem_nhds hm')).mono fun t h' => h'.le
  obtain ⟨m,hm,hm'⟩ := exists_between hv
  by_contra h
  apply no_oscillation he ho hx hj ht hQ hd hp hm'
  · exact (hb.frequently (gt_mem_nhds hm)).mono fun t h' => h'.le
  exact (not_eventually.mp h).mono fun t h' => le_of_not_gt h'

end Speissegger.Leaf
