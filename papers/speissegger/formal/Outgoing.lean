module

public import OutgoingQuestion
public import StrataAdapted
public import LeafGateLocal
public import LeafProof
public import Dulac.Flow.GermAlong
public import Speissegger.COne.Unique
public import Wilkie.UnaryNearZeroInterval

/-!
# Definite outgoing cells on the entire sphere

Analytic dependence in physical time gives a definable graph on
each compact solution segment. One of the finitely many cell tests
accumulates at time zero, hence holds on a whole right neighbourhood.
The velocity rules out point cells and transverse arcs. Uniqueness
compares arbitrary solution durations on their common initial interval.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Strata
open Question
set_option autoImplicit false

private theorem not_constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {v z : E} {t : ℝ} (hd : HasDerivAt γ v t) (hn : v ≠ 0)
    (he : ∀ᶠ s in 𝓝 t, γ s = z) : False :=
  hn (hd.unique ((hasDerivAt_const t z).congr_of_eventuallyEq he))

private theorem shape_no_stay {V : Plane → Plane} {A : Set Plane}
    (h : Shape V A true) {γ : ℝ → Plane} {t : ℝ}
    (hd : HasDerivAt γ (V (γ t)) t) (hn : V (γ t) ≠ 0)
    (he : ∀ᶠ s in 𝓝 t, γ s ∈ A) : False := by
  have hx : HasDerivAt (fun s => (γ s).1) (V (γ t)).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  cases h with
  | point z => exact not_constant hd hn he
  | vertical p _ hv =>
    obtain ⟨hp,hy⟩ := he.self_of_nhds
    have hh : (V (γ t)).1 ≠ 0 := by
      rw [← show (p,(γ t).2) = γ t from Prod.ext hp.symm rfl]
      exact (hv _ hy).mpr rfl
    exact not_constant hx hh (he.mono fun _ hs => hs.1)
  | @arc I f _ _ hf hv =>
    obtain ⟨hi,hf'⟩ := he.self_of_nhds
    have hy : HasDerivAt (fun s => (γ s).2) (V (γ t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have hc := (hf.1 _ hi).hasDerivAt.comp t hx
    have eq := hc.unique (hy.congr_of_eventuallyEq (he.mono fun _ hs => hs.2))
    apply (hv _ hi).mpr rfl
    unfold determinant
    rw [show ((γ t).1,f (γ t).1) = γ t from Prod.ext rfl hf',mul_comm,eq,sub_self]

variable {X : Space → Space} {K : Set (Set Plane)} {g : Set Plane → Bool}
  {p : Space} {H : Set Space} {γ η : ℝ → Space} {t : ℝ}

private theorem enters_regular (hX : Sphere.Tangent X) (hk : Planar (planeField X) K g)
    (hH : H ∈ insert {omitted} (interiors K)) (he : Enters X p H) :
    H ∈ interiors (selected (planeField X) K g false) := by
  obtain ⟨t,ht,γ,_,hγ,hinto⟩ := he
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr ht
  obtain ⟨hd,hn,hm⟩ := hγ _ (Ioo_subset_Icc_self hs)
  have hev : ∀ᶠ u in 𝓝 s, γ u ∈ H := eventually_of_mem (isOpen_Ioo.mem_nhds hs) hinto
  rcases hH with rfl | ⟨A,hA,rfl⟩
  · exact (not_constant hd hn hev).elim
  obtain ⟨z,hz,he⟩ := hinto hs
  have hr : planeField X z ≠ 0 := by
    have hz' : X (liftPoint z) ≠ 0 := he.symm ▸ hn
    rw [Example.ordinary_velocity]
    exact (not_congr (Sphere.velocity_zero (hX _ (Sphere.embed_mem z)))).mpr hz'
  have hreg := hk.regular hA hz hr
  refine ⟨A,⟨hA,hreg,?_⟩,rfl⟩
  cases hb : g A with
  | false => rfl
  | true =>
    have hpos : ∀ᶠ u in 𝓝 s, position (γ u) ∈ A := by
      filter_upwards [hev] with u hu
      obtain ⟨w,hw,hw'⟩ := hu
      rwa [← hw',position_lift]
    have hder : HasDerivAt (fun u => position (γ u)) (planeField X (position (γ s))) s := by
      rw [Example.ordinary_velocity,position_inv hm (he ▸ lift_ne z)]
      exact Sphere.project_deriv hd hm (he ▸ lift_ne z)
    exact (shape_no_stay (hb ▸ (hk.2.2.2 A hA).2.1) hder (hreg _ hpos.self_of_nhds) hpos).elim

open DulacOmin

private theorem ambient_run {Y : Space → Space} (he : EqOn X Y sphere)
    (ha : AnalyticOnNhd ℝ Y sphere) (hγ : Leaf.RegularRun X sphere (Icc 0 t) γ) :
    ∀ u ∈ Icc 0 t, Dulac.GermFlow.Solution (fun w : ℝ × Space => Y w.2) 0 γ u := by
  intro u hu
  obtain ⟨hd,_,hm⟩ := hγ u hu
  exact ⟨hd.congr_deriv (he hm),(ha _ hm).comp_of_eq analyticAt_snd rfl⟩

/-- Physical time is usable on each compact segment. There is no claim
of definability in time on an unbounded interval. -/
theorem run_definable (hX : AnalyticField X) (ht : 0 < t)
    (hγ : Leaf.RegularRun X sphere (Icc 0 t) γ) : DefMap sourceAtoms (Ioo 0 t) γ := by
  obtain ⟨_,Y,he,ha⟩ := hX.ambient
  obtain ⟨f,U,hU,δ,hδ,href,hf⟩ :=
    Dulac.GermFlow.analytic_along (0 : ℝ) ht.le (ambient_run he ha hγ)
  let ξ := fun u => f ((0,γ 0),u)
  have hξ : AnalyticOnNhd ℝ ξ (Icc 0 t) := by
    intro u hu
    have h := ((hf _ (mem_of_mem_nhds hU)).2 u ⟨by linarith [hu.1],by linarith [hu.2]⟩).1
    exact h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨_,_,hs,_,hg⟩ := compact_analytic_graph (T := sourceAtoms) isCompact_Icc hξ
  have hI : Definable sourceAtoms (Ioo 0 t) :=
    ((DefMap.const 0).less DefMap.var).inter (DefMap.var.less (DefMap.const t))
  exact (DefMap.restrict hg hI (Ioo_subset_Icc_self.trans hs)).congr
    (fun _ hu => href _ (Ioo_subset_Icc_self hu))

private theorem Enters.every_run (he : Enters X p H) {Y : Space → Space} (hY : EqOn X Y sphere)
    (ha : ∀ x ∈ sphere, ContDiffAt ℝ 1 Y x)
    (ht : 0 < t) (h₀ : γ 0 = p) (hγ : Leaf.RegularRun X sphere (Icc 0 t) γ) :
    ∃ δ > (0 : ℝ), δ ≤ t ∧ MapsTo γ (Ioo 0 δ) H := by
  obtain ⟨s,hs,η,h₀',hη,hm⟩ := he
  have sol {r : ℝ} {ξ : ℝ → Space} (hξ : Leaf.RegularRun X sphere (Icc 0 r) ξ)
      {u : ℝ} (hu : u ∈ Icc 0 r) : Speissegger.COne.Solution Y ξ u :=
    ⟨(hξ u hu).1.congr_deriv (hY (hξ u hu).2.2),ha _ (hξ u hu).2.2⟩
  have hag : EqOn γ η (Icc 0 (min s t)) := Speissegger.COne.Solution.unique
    (fun _ hu => sol hγ (Icc_subset_Icc_right (min_le_right _ _) hu))
    (fun _ hu => sol hη (Icc_subset_Icc_right (min_le_left _ _) hu))
    (h₀.trans h₀'.symm)
  refine ⟨min s t,lt_min hs ht,min_le_right _ _,fun u hu => ?_⟩
  rw [hag (Ioo_subset_Icc_self hu)]
  exact hm (Ioo_subset_Ioo_right (min_le_left _ _) hu)

private theorem Enters.closure (he : Enters X p H) : p ∈ closure H := by
  obtain ⟨t,ht,γ,rfl,hγ,hm⟩ := he
  have h := (hγ 0 (left_mem_Icc.mpr ht.le)).1.continuousAt.tendsto
  apply mem_closure_of_tendsto (h.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  exact eventually_of_mem (Ioo_mem_nhdsGT ht) hm

private theorem choose_cell (hX : AnalyticField X) {J : Set (Set Space)}
    (hj : Partition J sphere) (hd : ∀ H ∈ J, Definable sourceAtoms H)
    (hp : p ∈ sphere) (hn : X p ≠ 0) : ∃ H ∈ J, Enters X p H := by
  obtain ⟨γ,h₀,hγ⟩ := LeafGate.open_through hX hp hn self_mem_nhdsWithin 0
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hγ
  let t := b/2
  have ht : 0 < t := half_pos hb
  have hr : Leaf.RegularRun X sphere (Icc 0 t) γ :=
    fun u hu => hs ⟨ha.trans_le hu.1,hu.2.trans_lt (half_lt_self hb)⟩
  let _ := hj.1.to_subtype
  let T := fun H : J => Ioo 0 t ∩ γ ⁻¹' H.val
  have hsub : Ioo 0 t ⊆ ⋃ H, T H := by
    intro u hu
    obtain ⟨H,hH,hm⟩ := (show γ u ∈ ⋃₀ J by rw [hj.2.1]; exact (hr _ (Ioo_subset_Icc_self hu)).2.2)
    exact mem_iUnion_of_mem ⟨H,hH⟩ ⟨hu,hm⟩
  have hc : (0 : ℝ) ∈ closure (⋃ H, T H) :=
    closure_mono hsub (by rw [closure_Ioo ht.ne]; exact left_mem_Icc.mpr ht.le)
  rw [closure_iUnion_of_finite] at hc
  obtain ⟨H,hH⟩ := mem_iUnion.mp hc
  have hdef : Definable sourceAtoms (T H) := (run_definable hX ht hr).preimage (hd _ H.property)
  obtain ⟨r,hr',hnear⟩ := (oMinimal source_tests _ hdef).exists_Ioo_zero_subset (fun _ hu => hu.1.1) hH
  exact ⟨H.val,H.property,min r t,lt_min hr' ht,γ,h₀,
    fun _ hu => hr _ (Icc_subset_Icc_right (min_le_right _ _) hu),
    fun _ hu => (hnear (Ioo_subset_Ioo_right (min_le_left _ _) hu)).2⟩

theorem outgoing_of_enters (hX : Sphere.Tangent X) {Y : Space → Space}
    (hY : EqOn X Y sphere) (ha : ∀ x ∈ sphere, ContDiffAt ℝ 1 Y x)
    (hk : Planar (planeField X) K g)
    (h : ∀ p ∈ sphere, X p ≠ 0 → ∃ H ∈ insert {omitted} (interiors K), Enters X p H) :
    Outgoing X K g := by
  have hj := sphere_partition hk.1
  intro p hp hn
  obtain ⟨H,hH,he⟩ := h p hp hn
  refine ⟨H,enters_regular hX hk hH he,he,?_,?_,fun _ ht _ h₀ hγ => he.every_run hY ha ht h₀ hγ⟩
  · rintro D hD ⟨t,ht,γ,h₀,hγ,hm⟩
    obtain ⟨δ,hδ,hδt,hin⟩ := he.every_run hY ha ht h₀ hγ
    obtain ⟨u,hu⟩ := nonempty_Ioo.mpr hδ
    by_contra hne
    exact disjoint_left.mp (hj.2.2.2 D hD H hH hne) (hm (Ioo_subset_Ioo_right hδt hu)) (hin hu)
  exact fun D hD hmem => sphere_incident hk.2.1 H hH D hD ⟨p,hmem,he.closure⟩

/-- A single incident non-gate cell receives every forward solution
from the base point. The proof works for any such stratification. -/
theorem outgoing : OutgoingClaims := by
  intro X hX K g hk
  let J := insert {omitted} (interiors K)
  have hj : Partition J sphere := sphere_partition hk.1
  have hd : ∀ H ∈ J, Definable sourceAtoms H := by
    rintro _ (rfl | ⟨A,hA,rfl⟩)
    · exact (Region.point omitted).definable
    exact (described hX (hk.2.2.2 A hA).1).lift.definable
  obtain ⟨ht,Y,he,ha⟩ := hX.ambient
  apply outgoing_of_enters ht he (fun x hx => (ha x hx).contDiffAt) hk
  exact fun p hp hn => choose_cell hX hj hd hp hn

/-- The initial cluster-point test on an open leaf, as used by
`LeafGate.nextEnd`, detects the same outgoing cell. This implication
does not require a regular terminal endpoint or maximality. -/
theorem enters_of_cluster (hX : AnalyticField X) (hk : Planar (planeField X) K g)
    (hH : H ∈ interiors (selected (planeField X) K g false)) (hp : p ∈ sphere)
    (hn : X p ≠ 0) {a b : Option ℝ} (hi : (times a b).Nonempty)
    (hr : Leaf.RegularRun X H (times a b) γ) (hc : MapClusterPt p (leftEnd a) γ) :
    Enters X p H := by
  have hs : H ⊆ sphere := by
    obtain ⟨A,_,rfl⟩ := hH
    exact lift_subset A
  obtain ⟨q,_,hq,_,_⟩ := hr.ori.limits hi hs ((hk.adapted hX).signs _ hH)
  have he : p = q := eq_of_nhds_neBot (hc.clusterPt.mono hq).neBot
  rw [← he] at hq
  obtain ⟨s,hs'⟩ := hi
  have hy := hs (hr _ hs').2.2
  have hm : Sphere.Passage X H p (γ s) := by
    refine ⟨hp,hy,hn,(hr _ hs').2.1,a,some s,γ,?_,?_,hq,
      (hr _ hs').1.continuousAt.continuousWithinAt⟩
    · exact Filter.nonempty_of_mem (left_before hs')
    intro u hu
    obtain ⟨hd,hn',hmem⟩ := hr _ (before_sub hs' hu)
    exact ⟨hd,hn',hmem,hs hmem⟩
  obtain ⟨_,Y,hY,ha⟩ := hX.ambient
  have hw := (hm.congr hY).travel (ha _ hp).continuousAt (ha _ hy).continuousAt
  obtain ⟨t,η,hη,h₀,_⟩ := (hw.first.agree hY.symm).travel
  exact ⟨t,hη.lt,η,h₀,fun u hu => ⟨hη.deriv u hu,hη.regular u hu,hη.surface hu⟩,hη.inside⟩

end Speissegger.Strata
