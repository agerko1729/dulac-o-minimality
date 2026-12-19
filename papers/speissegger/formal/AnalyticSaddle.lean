module

public import DulacOmin.ResolutionSector
public import Speissegger.COne.Global
public import Speissegger.ItineraryBalls
public import Speissegger.Subanalytic.Uniform

@[expose] public section

/-!
# Analytic topological saddles in the Dulac expansion

The orbital chart gives injectivity of regular trajectories and at most
one crossing per transverse piece. The uniform depth theorem applied
with the *complement* of the allowed domain counts only pieces inside
that domain. This gives definability of an entire reach relation using
the monotone passages of the extended field. The chart itself need not
be definable.

Restricting a single analytic field to a small open ball suffices.
Uniqueness handles stationary solutions and the physical sector theorem
then gives actual first hits. No resolution data enter the argument.
-/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns

set_option autoImplicit false

namespace Speissegger.COne

private theorem fewCrossings_congr {X Y : Plane → Plane} {G : Set Plane}
    (h : FewCrossings X G) (he : EqOn Y X G) : FewCrossings Y G := by
  intro γ t hγ h₀ h₁
  have hv (s) (hs : s ∈ Icc 0 t) := he (hγ.in_domain Subset.rfl h₀ h₁ s hs).2.1
  obtain ⟨hi,hc⟩ := h γ t
    ⟨hγ.lt,fun s hs => (hγ.deriv s hs).congr_deriv (hv s hs),
      fun s hs => hv s hs ▸ hγ.regular s hs,hγ.inside⟩ h₀ h₁
  refine ⟨hi,?_⟩
  rintro _ ⟨I,f,v,rfl,hI,hf,hv',ht⟩ hsub hz
  refine hc _ ⟨I,f,v,rfl,hI,hf,hv',?_⟩ hsub ?_
  · intro s hs
    rw [← he (hsub (mem_image_of_mem _ hs))]
    exact ht s hs
  intro x hx
  rw [← he (hsub hx)]
  exact hz x hx

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {D G : Set (A × Plane)}

/-- The same depth bound works for every allowed interior inside `G`.
Removing an arbitrary outlet from the interior gives positive-time first hits. -/
theorem domain_relations (hv : DefMap sourceAtoms D V)
    (hm : Recovery.MonotoneFamily sourceAtoms (D.indicator V)) (hr : RegularDomain D V)
    (hg : Definable sourceAtoms G) (hsub : G ⊆ D)
    (hf : ∀ a, FewCrossings (fun z => V (a,z)) (sliceAt G a)) :
    Definable sourceAtoms (Cone.reach V G) ∧
      ∀ S, Definable sourceAtoms S → Definable sourceAtoms (Cone.hits V G S) := by
  classical
  obtain ⟨n,hn⟩ := depth_of_crossings source_tests (indicator_definable hv) hr.extended hg.compl
  have hret (H : Set (A × Plane)) (hh : Definable sourceAtoms H) (hs : H ⊆ G) :
      Definable sourceAtoms (returns V G H) := by
    apply returns_definable_of_marks
    have he : markedReturns (D.indicator V) G H = markedReturns V G H := by
      rw [marks_domain, inter_eq_left.mpr hsub, inter_eq_left.mpr (hs.trans hsub)]
    rw [← he]
    apply Recovery.global_marks_of_depth hm hg hh n
    intro a γ t h h₀ h₁
    have hc : FewCrossings (fun z => D.indicator V (a,z)) (sliceAt G a) :=
      fewCrossings_congr (hf a) (fun _ hx => indicator_of_mem (hsub hx) V)
    obtain ⟨hi,hc'⟩ := hc γ t ⟨h.lt,h.deriv,h.regular,fun _ hz => hs (h.inside _ hz)⟩ h₀ h₁
    apply hn a _ (Set.disjoint_left.mpr fun _ hx hng => hng (hs hx)) γ t h hi
    exact fun _ ht hd => hc' _ ht (fun _ hx => not_not.mp (Set.disjoint_left.mp hd hx))
  constructor
  · have he : Cone.reach V G = returns V G G := Set.ext fun ⟨a,x,y⟩ =>
      reach_iff (X := fun z => V (a,z)) (G := sliceAt G a) (x := x) (y := y)
    rw [he]
    exact hret _ hg Subset.rfl
  intro S hs
  have he : Cone.hits V G S = {w | (w.1,w.2.2) ∈ S} ∩ returns V G (G \ S) :=
    Set.ext fun ⟨a,x,y⟩ =>
      hits_iff (X := fun z => V (a,z)) (G := sliceAt G a) (S := sliceAt S a) (x := x) (y := y)
  rw [he]
  let p := DefMap.var (T := sourceAtoms) (X := A × Ends)
  exact ((p.fst.pair p.snd.snd).test hs).inter (hret _ (hg.inter hs.compl) sdiff_subset)

/-- Joint definability for a globally subanalytic family. The orbital
charts on the nonempty fibres may vary arbitrarily with the parameter. -/
theorem chart_domains (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hg : Definable sourceAtoms G) (hsub : G ⊆ D)
    (hc : ∀ a, (sliceAt G a).Nonempty → ∃ (U Z : Set Plane) (e : U ≃ₜ Z),
      IsOpen U ∧ IsOpen Z ∧ sliceAt G a ⊆ U ∧ AnalyticOnNhd ℝ (fun z => V (a,z)) U ∧
        Resolution.OrbitalChart (fun z => V (a,z)) U Z e) :
    Definable sourceAtoms (Cone.reach V G) ∧
      ∀ S, Definable sourceAtoms S → Definable sourceAtoms (Cone.hits V G S) := by
  apply domain_relations hv.definable (Subanalytic.Phase.coverage.global_monotone hv hr) hr hg hsub
  intro a γ t h h₀ h₁
  obtain ⟨U,Z,e,hu,hz,hs,ha,he⟩ := hc a ⟨γ 0,h₀⟩
  exact he.fewCrossings hu hz ha hs γ t h h₀ h₁

end Speissegger.COne

namespace Speissegger.Subanalytic

private theorem compatible_ball (o : Plane) (r : ℝ) : Compatible (Metric.ball o r) := by
  have hi (a b : ℝ) : Compatible (Ioo a b) := by
    intro X p K f hf hh
    exact (K.lt (K.const a) (K.of_maps hf) (hh.mono fun _ h => h.1)).and
      (K.lt (K.of_maps hf) (K.const b) (hh.mono fun _ h => h.2))
  have he : Metric.ball o r =
      {w | w.1 ∈ Ioo (o.1-r) (o.1+r) ∧ w.2 ∈ Ioo (o.2-r) (o.2+r)} := by
    ext w
    simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt,mem_ofPred_eq,mem_Ioo]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> constructor <;> constructor <;> linarith
  rw [he]
  intro X p K f hf hh
  exact Compatible.inter (Compatible.preimage (hi (o.1-r) (o.1+r)) COne.respects_fst)
    (Compatible.preimage (hi (o.2-r) (o.2+r)) COne.respects_snd) K hf hh

/-- Analyticity through the closed ball ensures compatibility even for
ultrafilters converging to its boundary from inside. -/
theorem respects_ball {o : Plane} {r : ℝ} {V : Plane → Plane}
    (ha : AnalyticOnNhd ℝ V (Metric.closedBall o r)) :
    Respects ((Metric.ball o r).indicator V) := by
  intro X p K f hf L
  have hb : Compatible (Metric.ball o r) := compatible_ball o r
  by_cases h : ∀ᶠ x in p.u, f x ∈ Metric.ball o r
  · have hc : Metric.closedBall o r ∈ p.u.map f :=
      h.mono fun _ hx => Metric.ball_subset_closedBall hx
    obtain ⟨c,hc',ht⟩ := (isCompact_closedBall o r).ultrafilter_le_nhds' _ hc
    refine K.congr (K.maps_analytic hf (K.lift_maps hf ht) (ha _ hc') L) ?_
    filter_upwards [hb K hf h] with x hx
    exact congrArg L (indicator_of_mem hx V).symm
  refine K.congr (K.const 0) ?_
  filter_upwards [hb.compl K hf (Ultrafilter.eventually_not.mpr h)] with x hx
  change 0 = L ((Metric.ball o r).indicator V (f x))
  rw [indicator_of_notMem hx V,map_zero]

end Speissegger.Subanalytic

namespace DulacOmin

open Transport

variable {V : Plane → Plane} {G U Z : Set Plane} {e : U ≃ₜ Z} {o : Plane}

/-- Equilibria add precisely the stationary diagonal to the regular run
relation. They do not add any first *positive*-time hit. -/
private theorem include_equilibria (hv : DefMap sourceAtoms G V) (ha : AnalyticOnNhd ℝ V G)
    (hr : Definable sourceAtoms (runSet V (Cone.regular V G)))
    (hh : ∀ B, Definable sourceAtoms B → Definable sourceAtoms (firstHit V (Cone.regular V G) B)) :
    Definable sourceAtoms (runSet V G) ∧
      ∀ B, Definable sourceAtoms B → Definable sourceAtoms (firstHit V G B) := by
  have dichotomy {t : ℝ} {γ : ℝ → Plane} (ht : 0 < t)
      (h : ∀ s ∈ Icc 0 t, HasDerivAt γ (V (γ s)) s ∧ γ s ∈ G) :
      (∀ s ∈ Icc 0 t, HasDerivAt γ (V (γ s)) s ∧ γ s ∈ Cone.regular V G) ∨
        (V (γ t) = 0 ∧ ∀ s ∈ Icc 0 t, γ s = γ t) := by
    have arc : Transport.Arc V (γ 0) (γ t) t γ :=
      ⟨ht,rfl,rfl,fun s hs => ⟨(h s hs).1,ha _ (h s hs).2⟩⟩
    by_cases he : V (γ t) = 0
    · have hc : Transport.Arc V (γ t) (γ t) t (fun _ => γ t) :=
        ⟨ht,rfl,rfl,fun _ _ => ⟨by rw [he]; exact hasDerivAt_const _ _,
          ha _ (h _ (right_mem_Icc.mpr ht.le)).2⟩⟩
      refine .inr ⟨he,fun s hs => ?_⟩
      have hk := sub_le_self t hs.1
      simpa only [sub_sub_cancel] using arc.reverse.agree hc.reverse (sub_nonneg.mpr hs.2) hk hk
    exact .inl fun s hs => ⟨(h s hs).1,(h s hs).2,arc.nonstationary he hs⟩
  have he : runSet V G = runSet V (Cone.regular V G) ∪
      {w : Plane × Plane | w.1 = w.2 ∧ w.2 ∈ G ∧ V w.2 = 0} := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨t,γ,ht,rfl,rfl,h⟩
      rcases dichotomy ht h with hn | ⟨hz,hc⟩
      · exact .inl ⟨t,γ,ht,rfl,rfl,hn⟩
      exact .inr ⟨hc _ (left_mem_Icc.mpr ht.le),(h _ (right_mem_Icc.mpr ht.le)).2,hz⟩
    rintro (h | ⟨heq,hy,hz⟩)
    · exact Cone.runs_mono h (fun _ hx => hx.1)
    change V y = 0 at hz
    exact ⟨1,fun _ => y,zero_lt_one,heq.symm,rfl,fun _ _ =>
      ⟨by rw [hz]; exact hasDerivAt_const _ _,hy⟩⟩
  let p := DefMap.var (T := sourceAtoms) (X := Plane × Plane)
  rw [he]
  refine ⟨hr.union ((plane_eq p.fst p.snd).inter (p.snd.test (hv.preimage .origin))),?_⟩
  intro B hB
  have he' : firstHit V G B = firstHit V (Cone.regular V G) B := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨hy,t,γ,ht,hx,heq,h,havoid⟩
      rcases dichotomy ht h with hn | ⟨_,hc⟩
      · exact ⟨hy,t,γ,ht,hx,heq,hn,havoid⟩
      obtain ⟨s,hs,hs'⟩ := exists_between ht
      exact (havoid s ⟨hs,hs'⟩ (((hc s ⟨hs.le,hs'.le⟩).trans heq).symm ▸ hy)).elim
    rintro ⟨hy,t,γ,ht,hx,heq,h,havoid⟩
    exact ⟨hy,t,γ,ht,hx,heq,fun s hs => ⟨(h s hs).1,(h s hs).2.1⟩,havoid⟩
  rw [he']
  exact hh B hB

/-- Both relations are definable on any definable mask inside the
ball, with the mask imposed also at the two endpoints. -/
theorem analytic_chart_relations (he : Resolution.OrbitalChart V U Z e)
    (hu : IsOpen U) (hz : IsOpen Z) (ha : AnalyticOnNhd ℝ V U)
    {r : ℝ} (hb : Metric.closedBall o r ⊆ U) (hg : Definable sourceAtoms G)
    (hs : G ⊆ Metric.ball o r) :
    Definable sourceAtoms (runSet V G) ∧
      ∀ B, Definable sourceAtoms B → Definable sourceAtoms (firstHit V G B) := by
  let H := Metric.ball o r
  have hH : Definable sourceAtoms H := Speissegger.Itinerary.plane_ball o r
  have hi : H ⊆ U := Metric.ball_subset_closedBall.trans hb
  obtain ⟨_,_,hk,_,hf⟩ :=
    compact_analytic_graph (T := sourceAtoms) (isCompact_closedBall o r) (ha.mono hb)
  have hv : DefMap sourceAtoms H V := DefMap.restrict hf hH (Metric.ball_subset_closedBall.trans hk)
  let X := fun w : ℝ × Plane => V w.2
  let D := {w : ℝ × Plane | w.2 ∈ H}
  let K := {w : ℝ × Plane | w.2 ∈ G}
  let p := DefMap.var (T := sourceAtoms) (X := ℝ × Plane)
  have hD : Definable sourceAtoms D := p.snd.test hH
  have hX : DefMap sourceAtoms D X :=
    hv.comp (p.snd.restrict hD (subset_univ _)) (fun _ hx => hx)
  have hreg : Speissegger.COne.RegularDomain D X :=
    fun _ => ⟨Metric.isOpen_ball,fun x hx => (ha x (hi hx)).contDiffAt.contDiffWithinAt⟩
  have hcompat : Speissegger.Subanalytic.Respects (D.indicator X) := by
    intro B u L f h
    exact Speissegger.Subanalytic.Respects.comp (Speissegger.Subanalytic.respects_ball (ha.mono hb))
      Speissegger.COne.respects_snd L h
  have hm : Speissegger.Recovery.MonotoneFamily sourceAtoms (D.indicator X) :=
    Speissegger.Subanalytic.Phase.coverage.monotone hcompat hreg.extended
      (Speissegger.COne.indicator_definable hX)
  obtain ⟨hr,hh⟩ := Speissegger.COne.domain_relations (G := K) hX hm hreg
    (p.snd.test hg) (fun _ hx => hs hx) (fun _ => he.fewCrossings hu hz ha (hs.trans hi))
  let q := (DefMap.const (T := sourceAtoms) (0 : ℝ)).pair (DefMap.var (X := Plane × Plane))
  exact include_equilibria (hv.restrict hg hs) (ha.mono (hs.trans hi)) (q.test hr)
    (fun _ hB => q.test (hh _ (p.snd.test hB)))

/-- One arbitrarily small neighbourhood works for all physical first
hits and all analytic sections, in the same expansion as for elementary saddles. -/
theorem analytic_saddle_passage (he : Resolution.OrbitalChart V U Z e)
    (hu : IsOpen U) (hz : IsOpen Z) (ho : o ∈ U) (ha : AnalyticOnNhd ℝ V U) :
    IndividualPassage sourceAtoms V o := by
  intro W hW
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hW (hu.mem_nhds ho))
  let H := Metric.ball o (r/2)
  have hb : Metric.closedBall o (r/2) ⊆ W ∩ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hs
  have hd : Definable sourceAtoms H := Speissegger.Itinerary.plane_ball _ _
  obtain ⟨hrun,hhit⟩ := analytic_chart_relations he hu hz ha (hb.trans inter_subset_right) hd Subset.rfl
  refine ⟨H,Metric.isOpen_ball,Metric.mem_ball_self (half_pos hr),
    Metric.ball_subset_closedBall.trans (hb.trans inter_subset_left),hd,hrun,fun B _ => hhit B,?_⟩
  intro I J i j hI hJ hc hc' hi hj _
  obtain ⟨_,_,hsI,_,hgi⟩ := compact_analytic_graph (T := sourceAtoms) hc hi
  obtain ⟨_,_,hsJ,_,hgj⟩ := compact_analytic_graph (T := sourceAtoms) hc' hj
  have h₁ := DefMap.restrict hgi hI (subset_closure.trans hsI)
  have h₂ := DefMap.restrict hgj hJ (subset_closure.trans hsJ)
  exact section_definable h₁ h₂ (hhit _ h₂.image)

/-- The prescribed transverse transition of §8.2, at an arbitrary
centre of the chart. No resolution or linearization is required. -/
theorem analytic_topological_saddle (he : Resolution.OrbitalChart V U Z e)
    (hu : IsOpen U) (hz : IsOpen Z) (ho : o ∈ U) (ha : AnalyticOnNhd ℝ V U) :
    Resolution.LocalGraphs sourceAtoms V U o := by
  obtain ⟨H,hH,h₀,hs,_,hr,_,_⟩ := analytic_saddle_passage he hu hz ho ha U (hu.mem_nhds ho)
  refine ⟨H,hH,h₀,hs,fun s t D hd => ?_⟩
  have hF := he.integral hu hz ha
  have hw {x} (hx : x ∈ s.interval) :=
    Cone.runs_mono (hd x hx).2 (show Cone.regular V H ⊆ H from fun _ hy => hy.1)
  have heq : graphOn s.interval D = {w : Plane | w ∈ s.interval ×ˢ t.interval ∧
      (s.curve w.1,t.curve w.2) ∈ runSet V H} := by
    ext ⟨x,y⟩
    constructor
    · change x ∈ s.interval ∧ D x = y → _
      rintro ⟨hx,rfl⟩
      exact ⟨⟨hx,(hd x hx).1⟩,hw hx⟩
    rintro ⟨⟨hx,hy⟩,hxy⟩
    exact ⟨hx,t.injective hF (hd x hx).1 hy
      ((hF.per (Cone.runs_mono (hw hx) hs)).symm.trans (hF.per (Cone.runs_mono hxy hs)))⟩
  rw [DefMap,heq]
  exact (s.definable.prod t.definable).preimage hr

/-- The true positive-time first-hit germ in the original sector. -/
theorem analytic_saddle_transition (he : Resolution.OrbitalChart V U Z e)
    (hu : IsOpen U) (hz : IsOpen Z) (ho : o ∈ U) (ha : AnalyticOnNhd ℝ V U)
    {C : Model.Sector V o} {i j : ℝ → Plane} (hg : C.Gates i j) :
    ∃ d b f, C.Realizes i j f d b ∧ Tendsto f (𝓝[>] 0) (𝓝[>] 0) ∧
      DefMap sourceAtoms (Ioo 0 d) f :=
  hg.definable (ha o ho) (analytic_saddle_passage he hu hz ho ha)

end DulacOmin
