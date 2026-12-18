import Short.TilingLocal
import Short.KneserClassical
import Short.Seed

/-! Obtain the global real Abel coordinate from a holomorphic map given
only on the initial region. The identity on the straight edge first
extends to an identity of analytic germs at its real point. -/
noncomputable section
namespace Short.Kneser
open Set Filter Function
open scoped Topology

variable {L : ℂ} {F : ℂ → ℂ}

private theorem on_segment (pt : IsUpperFixed L) {x : ℝ}
    (hx : x ∈ Icc L.re (Real.exp L.re)) : (x : ℂ) ∈ initialRegion L := by
  apply pt.subset_initialRegion
  rcases eq_or_lt_of_le hx.2 with rfl|h
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (pt.re.mem_real ⟨hx.1,h⟩)

private theorem edge_germ (pt : IsUpperFixed L)
    (hf : AnalyticOnNhd ℂ F (initialRegion L))
    (he : ∀ z ∈ tile L.re, z.re = L.re → F (Complex.exp z) = F z + 1) :
    ∀ᶠ x : ℝ in 𝓝 L.re, F (Real.exp x) = F x + 1 := by
  have ht : (L.re : ℂ) ∈ tile L.re :=
    pt.re.mem_real ⟨le_rfl,by linarith [Real.add_one_le_exp L.re]⟩
  have hx : AnalyticAt ℂ (F ∘ Complex.exp) (L.re : ℂ) :=
    (hf _ (pt.exp_seam ht rfl)).comp analyticAt_cexp
  have hy : AnalyticAt ℂ (fun z => F z + 1) (L.re : ℂ) :=
    (hf _ (pt.tile_subset ht)).add analyticAt_const
  have hh : (L.re : ℂ) ∈ closure ({z | F (Complex.exp z) = F z + 1} \ {(L.re : ℂ)}) := by
    let u := fun t : ℝ => (L.re : ℂ) + (t : ℂ) * Complex.I
    have hc : Continuous u := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hu : Tendsto u (𝓝[>] 0) (𝓝 (L.re : ℂ)) := by
      simpa [u] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto hu
    have hb : ∀ᶠ w in 𝓝 (L.re : ℂ), ‖w‖ < Real.exp L.re :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const ht.2
    filter_upwards [hu.eventually hb,eventually_mem_nhdsWithin] with t ht hp
    have hre : (u t).re = L.re := by simp [u]
    exact ⟨he _ ⟨hre.ge,ht⟩ hre,by simp [u,(show 0 < t from hp).ne']⟩
  have hg := (hx.frequently_eq_iff_eventually_eq hy).mp
    (mem_closure_ne_iff_frequently_within.mp hh)
  filter_upwards [(Complex.continuous_ofReal.tendsto L.re).eventually hg] with x hx
  rwa [Complex.ofReal_exp]

private def localSeed (F : ℂ → ℂ) (a t : ℝ) : ℝ :=
  if t < a then (F (Real.exp t)).re - 1 else (F t).re

private theorem seed_step (pt : IsUpperFixed L) :
    ∀ᶠ x in 𝓝 (0:ℝ), localSeed F L.re (Real.exp x) = localSeed F L.re x + 1 := by
  have he : L.re < Real.exp 0 := by rw [Real.exp_zero]; exact pt.re.lt_one
  filter_upwards [eventually_lt_nhds pt.re.pos,continuousAt_const.eventually_lt
    Real.continuous_exp.continuousAt he] with x hx hv
  rw [localSeed,localSeed,ite_eq_right hv.not_gt,ite_eq_left hx,sub_add_cancel]

private theorem seed_an (pt : IsUpperFixed L) (hf : AnalyticOnNhd ℂ F (initialRegion L))
    (he : ∀ z ∈ tile L.re, z.re = L.re → F (Complex.exp z) = F z + 1) :
    AnalyticOnNhd ℝ (localSeed F L.re) (Icc 0 1) := by
  have hseg : AnalyticOnNhd ℝ (fun t : ℝ => (F t).re) (Icc L.re (Real.exp L.re)) := by
    intro t ht
    have hr : AnalyticAt ℝ F (t : ℂ) := (hf _ (on_segment pt ht)).restrictScalars
    exact (Complex.reCLM.analyticAt _).comp (hr.comp (Complex.ofRealCLM.analyticAt t))
  intro t ht
  rcases lt_or_ge t L.re with h | h
  · have hlow : L.re ≤ Real.exp t := pt.re.lt_one.le.trans (Real.one_le_exp_iff.mpr ht.1)
    have hg := hseg (Real.exp t) ⟨hlow,(Real.exp_lt_exp.mpr h).le⟩
    have hh : AnalyticAt ℝ (fun x : ℝ => (F (Real.exp x)).re - 1) t :=
      (hg.comp analyticAt_rexp).sub analyticAt_const
    refine hh.congr ?_
    filter_upwards [eventually_lt_nhds h] with x hx
    rw [localSeed,ite_eq_left hx]
  · have hhigh := ht.2.trans (Real.one_le_exp_iff.mpr pt.re.pos.le)
    refine (hseg t ⟨h,hhigh⟩).congr ?_
    rcases eq_or_lt_of_le h with rfl|h'
    · filter_upwards [edge_germ pt hf he] with x hx
      simp only [localSeed,hx,Complex.add_re,Complex.one_re,add_sub_cancel_right,ite_self]
    · filter_upwards [eventually_gt_nhds h'] with x hx
      rw [localSeed,ite_eq_right hx.not_gt]

/-- A normalized injective holomorphic map on the initial region which
is real on its real segment and satisfies the Abel equation on the
straight edge gives a global real coordinate. -/
theorem initialData_of_initialRegion (pt : IsUpperFixed L)
    (hf : AnalyticOnNhd ℂ F (initialRegion L)) (hi : InjOn F (initialRegion L))
    (hn : F 1 = 0) (hr : ∀ x ∈ Icc L.re (Real.exp L.re), (F x).im = 0)
    (he : ∀ z ∈ tile L.re, z.re = L.re → F (Complex.exp z) = F z + 1) :
    ∃ A : ℝ → ℝ, InitialData A ∧ ∀ x ∈ Icc L.re (Real.exp L.re), F x = A x := by
  let f := localSeed F L.re
  let A := Seed.extend f
  have ha : ∀ x, AnalyticAt ℝ A x := Seed.extend_an (seed_an pt hf he) (seed_step pt)
  have he' : ∀ x, A (Real.exp x) = A x + 1 := Seed.extend_abel
  let S := Icc L.re (Real.exp L.re)
  have h₁ : 1 ∈ S := ⟨pt.re.lt_one.le,Real.one_le_exp_iff.mpr pt.re.pos.le⟩
  let C := fun x : ℝ => F (x : ℂ)
  let D := fun x : ℝ => (A x : ℂ)
  have hc : AnalyticOnNhd ℝ C S := by
    intro x hx
    have hx' : AnalyticAt ℝ F (x : ℂ) := (hf _ (on_segment pt hx)).restrictScalars
    exact hx'.comp (Complex.ofRealCLM.analyticAt x)
  have hd : ∀ x, AnalyticAt ℝ D x := fun x => (Complex.ofRealCLM.analyticAt _).comp (ha x)
  obtain ⟨c,hac,hc1⟩ := exists_between pt.re.lt_one
  have hc' : c ∈ S := ⟨hac.le, hc1.le.trans h₁.2⟩
  have hec : C =ᶠ[𝓝 c] D := by
    filter_upwards [Ioo_mem_nhds hac hc1] with t ht
    have ht' := Seed.extend_base (f:=f) ⟨(pt.re.pos.trans ht.1).le,ht.2⟩
    change A t = localSeed F L.re t at ht'
    rw [localSeed,ite_eq_right ht.1.le.not_gt] at ht'
    exact Complex.ext ht'.symm (hr t ⟨ht.1.le,ht.2.le.trans h₁.2⟩)
  have heg (x : ℝ) (hx : x ∈ S) : C =ᶠ[𝓝 x] D := by
    obtain ⟨r,hp,hb⟩ := Metric.mem_nhds_iff.mp (hc x hx).eventually_analyticAt
    have hU := IsPreconnected.union x hx (Metric.mem_ball_self hp)
      (convex_Icc L.re (Real.exp L.re)).isPreconnected (convex_ball x r).isPreconnected
    have hc'' : AnalyticOnNhd ℝ C (S ∪ Metric.ball x r) := fun w hw => hw.elim (hc w) (fun hw' => hb hw')
    have h := hc''.eqOn_of_preconnected_of_eventuallyEq (fun w _ => hd w) hU
      (mem_union_left _ hc') hec
    filter_upwards [Metric.ball_mem_nhds x hp] with w hw
    exact h (mem_union_right _ hw)
  have hagr (x : ℝ) (hx : x ∈ S) : F x = (A x : ℂ) := (heg x hx).self_of_nhds
  have hn' : A 1 = 0 := by
    have h := congrArg Complex.re (hagr 1 h₁)
    simpa [hn] using h.symm
  let G := fun z : ℂ => if z.im = 0 then (A z.re : ℂ) else F z
  have hgg (z : ℂ) (hz : z ∈ initialRegion L) : G =ᶠ[𝓝 z] F := by
    have hzre : z.re ∈ S :=
      ⟨hz.1, (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
        (hz.2.1.trans_eq pt.radius))⟩
    filter_upwards [(Complex.continuous_re.tendsto z).eventually (heg z.re hzre)] with w hw
    unfold G
    split_ifs with heq
    · have hew : (w.re : ℂ) = w := Complex.ext rfl heq.symm
      exact hw.symm.trans (congrArg F hew)
    · rfl
  have hg' : AnalyticOnNhd ℂ G (initialRegion L) :=
    fun z hz => (hf z hz).congr (hgg z hz).symm
  have hgi : InjOn G (initialRegion L) := fun z hz w hw heq =>
    hi hz hw ((hgg z hz).self_of_nhds.symm.trans (heq.trans (hgg w hw).self_of_nhds))
  exact ⟨A,⟨ha,hn',he',L,G,pt.fixed,pt.pos,pt.lt_pi,hg',hgi,by simp [G]⟩,hagr⟩

end Short.Kneser
