module

public import DulacOmin.Resolution
public import DulacOmin.ResolutionPolynomial
public import DulacOmin.ResolutionTranslate
public import DulacOmin.EndpointsTransition

@[expose] public section

/-!
# Topological saddles with sections in the original coordinates

The argument adapts the fixed translations in `EndpointsDulac`.
Both sections remain transverse. In the smaller neighborhood we
need only definability of prescribed transitions, so the analytic
case follows from the local chart hypotheses in `Resolved`. The
polynomial case needs no resolution.
-/

noncomputable section
open Set Function Filter Topology Dulac Dulac.Surface Hilbert16.Interior.Bridge
namespace DulacOmin.Resolution
open Transport

variable {T : Set Atom} {X : Plane → Plane} {U W : Set Plane} {o : Plane}
  {i j : ℝ → Plane}

private theorem neg_transverse {v w : Plane} (h : det v w ≠ 0) : det (-v) w ≠ 0 := by
  have he : det (-v) w = -det v w := by simp [det]; ring
  rw [he]
  exact neg_ne_zero.mpr h

private theorem translated {q : Plane} {γ : ℝ → Plane} {a : ℝ} (A : Window T X (i 0) a)
    (h : Arc X (i 0) q a γ) (hi : AnalyticAt ℝ i 0) (ht : det (X (i 0)) (deriv i 0) ≠ 0)
    (hq : U ∈ 𝓝 q) (hw : IsOpen W) (hsub : γ '' Icc 0 a ⊆ W) :
    ∃ d > 0, ∀ t ∈ Icc 0 d, i t ∈ A.U ∧ A.advance (i t) ∈ U ∧
      AnalyticAt ℝ (A.advance ∘ i) t ∧ det (X (A.advance (i t))) (deriv (A.advance ∘ i) t) ≠ 0 ∧
      ∀ s ∈ Icc 0 a, A.flow (i t,s) ∈ W := by
  let k := A.advance ∘ i
  have hk : AnalyticAt ℝ k 0 := (A.advance_analytic h.pos.le A.base).comp hi
  have he : k 0 = q := (A.arc h.pos A.base).endpoint h
  have hv : ContinuousAt (X ∘ k) 0 :=
    ((A.run _ A.base _ ⟨h.pos.le,A.more.le⟩).2.comp_of_eq hk rfl).continuousAt
  have hd : ContinuousAt (fun t => det (X (k t)) (deriv k t)) 0 :=
    (hv.fst.mul hk.deriv.continuousAt.snd).sub (hv.snd.mul hk.deriv.continuousAt.fst)
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), i t ∈ A.U ∧ k t ∈ U ∧ AnalyticAt ℝ k t ∧
      det (X (k t)) (deriv k t) ≠ 0 ∧ ∀ s ∈ Icc 0 a, A.flow (i t,s) ∈ W := by
    filter_upwards [hi.continuousAt (A.isOpen.mem_nhds A.base),hk.continuousAt (he.symm ▸ hq),
      hk.eventually_analyticAt,hd.eventually_ne (A.advance_transverse h.pos hi ht),
      hi.continuousAt.tendsto.eventually (A.near_arc h hw hsub)] with t h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁,h₂,h₃,h₄,h₅⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r/2,half_pos hr,fun t ht => hs ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  exact ht.2.trans_lt (half_lt_self hr)

/-- Only transitions on a whole transverse inlet interval are
needed. The neighborhood and the sector chart need not be definable. -/
def LocalGraphs (T : Set Atom) (X : Plane → Plane) (U : Set Plane) (o : Plane) : Prop :=
  ∃ W, IsOpen W ∧ o ∈ W ∧ W ⊆ U ∧ ∀ (s t : Section X U) (D : ℝ → ℝ),
    (∀ x ∈ s.interval, D x ∈ t.interval ∧
      Runs X (Cone.regular X W) (s.curve x) (t.curve (D x))) →
    DefMap T s.interval D

theorem LocalGraphs.localized (h : LocalGraphs T X U o) {f : ℝ → ℝ}
    (hi : AnalyticAt ℝ i 0) (hj : AnalyticAt ℝ j 0)
    (htr : det (X (i 0)) (deriv i 0) ≠ 0) (htr' : det (X (j 0)) (deriv j 0) ≠ 0)
    (hf : Tendsto f (𝓝[>] 0) (𝓝[>] 0))
    (hb : Approaching X o (i 0) (j 0)) (hc : LocalizedGerm X o i j f) :
    ∃ δ > 0, DefMap T (Ioo 0 δ) f := by
  obtain ⟨W,hw,h₀,hwU,hg⟩ := h
  obtain ⟨_,_,_,hh⟩ := hc
  obtain ⟨Y,hY,hpass⟩ := hh W (hw.mem_nhds h₀)
  obtain ⟨V,hsub,hvo,hv⟩ := mem_nhds_iff.mp (inter_mem hY (hw.mem_nhds h₀))
  obtain ⟨a,b,x,y,γ,η,hA,hB,hx,hy,_,hdj⟩ := hb V (hvo.mem_nhds hv)
  obtain ⟨A⟩ := hA.start ▸ analytic_window (T := T) hA.pos.le hA.run
  obtain ⟨B⟩ := hB.start ▸ analytic_window (T := T) hB.pos.le hB.run
  obtain ⟨D,E,hd₁,he₁,hd₂,he₂,hd⟩ := normal_separation hA.compact.isClosed hB.compact.isClosed hdj
  let k := A.advance ∘ i
  let l := B.advance ∘ j
  obtain ⟨r,hr,hk⟩ := translated A hA hi htr (hvo.mem_nhds hx) hd₁ hd₂
  obtain ⟨q,hq,hl⟩ := translated B hB hj (neg_transverse htr') (hvo.mem_nhds hy) he₁ he₂
  have hn (u) (hu : u ∈ Icc 0 q) : det (X (l u)) (deriv l u) ≠ 0 := by
    simpa only [l,comp_apply,Pi.neg_apply,neg_neg] using neg_transverse (hl _ hu).2.2.2.1
  have hp : ∀ᶠ u in 𝓝[>] (0:ℝ), f u ∈ Ioo 0 q ∧ Runs X (Cone.regular X W) (k u) (l (f u)) := by
    filter_upwards [hpass,Ioo_mem_nhdsGT hr,hf (Ioo_mem_nhdsGT hq)] with u h hu hv
    obtain ⟨t,ζ,hζ,_,hstay⟩ := h
    obtain ⟨h₁,h₂,_,_,h₃⟩ := hk _ (Ioo_subset_Icc_self hu)
    obtain ⟨h₄,h₅,_,_,h₆⟩ := hl _ (Ioo_subset_Icc_self hv)
    have ht := hζ.long A B hA.pos hB.pos h₁ h₄ h₃ h₆ hd
    have he : ζ a = k u := hζ.agree (A.arc hA.pos h₁) hA.pos.le (by linarith [hB.pos]) le_rfl
    have he' : ζ (t-b) = l (f u) :=
      hζ.reverse.agree (B.arc hB.pos h₄) hB.pos.le (by linarith [hA.pos]) le_rfl
    have hm := hstay a (t-b) hA.pos.le (sub_le_self _ hB.pos.le)
      (he.symm ▸ (hsub h₂).1) (he'.symm ▸ (hsub h₅).1)
    have hn' : X (l (f u)) ≠ 0 := fun hz => hn _ (Ioo_subset_Icc_self hv) (by simp [hz,det])
    have hmid := hζ.cut (b := t-b-a) hA.pos.le (by linarith) (by linarith [hB.pos])
    rw [add_sub_cancel,he,he'] at hmid
    exact ⟨hv,t-b-a,_,hmid.pos,hmid.start,hmid.finish,fun s hs =>
      ⟨(hmid.run _ hs).1,hm ⟨by linarith [hs.1],by linarith [hs.2]⟩,hmid.nonstationary hn' hs⟩⟩
  obtain ⟨d,hd,hp'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  let δ := min d r
  have hk' (u) (hu : u ∈ Icc 0 δ) := hk u (Icc_subset_Icc_right (min_le_right _ _) hu)
  let s : Section X U := ⟨0,δ,k,fun _ hu => (hk' _ hu).2.2.1,
    fun _ hu => hwU (hsub (hk' _ (Ioo_subset_Icc_self hu)).2.1).2,
    fun _ hu => (hk' _ (Ioo_subset_Icc_self hu)).2.2.2.1⟩
  let t : Section X U := ⟨0,q,l,fun _ hu => (hl _ hu).2.2.1,
    fun _ hu => hwU (hsub (hl _ (Ioo_subset_Icc_self hu)).2.1).2,
    fun _ hu => hn _ (Ioo_subset_Icc_self hu)⟩
  exact ⟨δ,lt_min hd hr,hg s t f (fun _ hu => hp' (Ioo_subset_Ioo_right (min_le_left _ _) hu))⟩

theorem LocalGraphs.sector (h : LocalGraphs T X U o)
    {C : Model.Sector X o} (hc : C.Gates i j) (ht : det (X (i 0)) (deriv i 0) ≠ 0) :
    ∃ d e f, C.Realizes i j f d e ∧ Tendsto f (𝓝[>] 0) (𝓝[>] 0) ∧ DefMap T (Ioo 0 d) f := by
  obtain ⟨f,hf,hsec,d,e,hd,he,hr⟩ := hc.transition
  obtain ⟨δ,hδ,hg⟩ := h.localized hc.inAnalytic hc.outAnalytic ht hc.transverse
    hf hc.approaching hsec.localized
  exact ⟨min δ d,e,f,⟨lt_min hδ hd,he,fun z hz => hr z ⟨hz.1,hz.2.trans (min_le_right _ _)⟩⟩,
    hf,hg.restrict (open_interval _ _) (Ioo_subset_Ioo_right (min_le_left _ _))⟩

theorem Resolved.sector {M : Type} [TopologicalSpace M] {proj : M → Plane} (h : Resolved X U proj)
    (hs : Supply T) (hc : ComponentTheorem T) {z : U ≃ₜ W} (hz : OrbitalChart X U W z)
    (hu : IsOpen U) (hw : IsOpen W) (h₀ : 0 ∈ U) (hv : X 0 = 0) (ha : AnalyticOnNhd ℝ X U)
    {C : Model.Sector X 0} (hg : C.Gates i j) (ht : det (X (i 0)) (deriv i 0) ≠ 0) :
    ∃ d e f, C.Realizes i j f d e ∧ Tendsto f (𝓝[>] 0) (𝓝[>] 0) ∧ DefMap T (Ioo 0 d) f :=
  LocalGraphs.sector (h.passage hs hc hz hu hw h₀ hv ha) hg ht

theorem OrbitalChart.polynomial_sector (hm : SquarePassage T) (hb : Returns.PlanarBound T)
    {P Q : Poly} {z : U ≃ₜ W} (h : OrbitalChart (field P Q) U W z)
    (hu : IsOpen U) (hw : IsOpen W) (ho : o ∈ U)
    {C : Model.Sector (field P Q) o} (hg : C.Gates i j)
    (ht : det (field P Q (i 0)) (deriv i 0) ≠ 0) :
    ∃ d e f, C.Realizes i j f d e ∧ Tendsto f (𝓝[>] 0) (𝓝[>] 0) ∧ DefMap T (Ioo 0 d) f :=
  LocalGraphs.sector (h.polynomial_passage hm hb hu hw ho) hg ht

end DulacOmin.Resolution
