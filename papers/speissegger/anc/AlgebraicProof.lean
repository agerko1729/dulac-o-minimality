module

public import AlgebraicCross
public import AlgebraicField
public import AlgebraicJet
public import AlgebraicLine
public import AlgebraicShadow
public import GlobalPlane
public import OrdersTopology

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.AlgebraicSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

section Marks

open Filter Topology
open Sphere (paint read chartField)
open CycleQuestion (Orbit LimitCycle IsolatedFixed sectionImage Detects)
open FamilyQuestion (expanded names)
variable {X : Space → Space} {S : Set Plane} {H : Set Space} {n : Space} {u : ℝ}

def mark (X : Space → Space) (n : Space) (S : Set Plane) (H : Set Space) (u : ℝ) :=
  ∃ x ∈ S, x.1 = u ∧ ∃ C, SphereCycles.Orbit X C ∧ C ⊆ H ∧ paint n x ∈ C

theorem isolated_mark (hn : n ∈ sphere) (hr : ContDiff ℝ 1 X) (ht : Sphere.Tangent X)
    (hreg : ∀ m ∈ sphere, ContDiff ℝ 1 (chartField m X)) (hs : Cycles.Section (chartField n X) S)
    (ho : IsOpen H) :
    (mark X n S H u ∧ ∀ᶠ v in 𝓝 u, mark X n S H v → v = u) ↔
      ∃ x ∈ S, x.1 = u ∧ ∃ C, LimitCycle sphere X C ∧ C ⊆ H ∧ paint n x ∈ C := by
  have hj (m) (hm : m ∈ sphere) := (hreg m hm).locallyLipschitz
  constructor
  · rintro ⟨⟨x,hx,rfl,C,hC,hH,hxc⟩,he⟩
    let W := {z : Space | mark X n S H (read n z).1 → (read n z).1 = x.1}
    have hw : W ∈ 𝓝 (paint n x) := by
      have h := (Sphere.read_continuousAt hn (Sphere.paint_visible hn x)).fst
      have hw' : ∀ᶠ v in 𝓝 (read n (paint n x)).1, mark X n S H v → v = x.1 := by
        rwa [Sphere.read_paint hn]
      exact h.tendsto.eventually hw'
    let K := {z ∈ H | ∀ D, SphereCycles.Orbit X D → D ⊆ H → z ∈ D → D = C}
    have hK : C ⊆ interior K := by
      intro p hp
      apply mem_interior_iff_mem_nhds.mpr
      have hh := shadow hn hr hj hs hC hp hxc (mem_image_of_mem _ hx) ho hH hw
      filter_upwards [hh,ho.mem_nhds (hH hp)] with z h hz
      refine ⟨hz,fun D hD hsub hm => ?_⟩
      obtain ⟨_,⟨hq,q,hq',rfl⟩,hw,_⟩ := h D hD hm
      change mark X n S H (read n (paint n q)).1 → (read n (paint n q)).1 = x.1 at hw
      rw [Sphere.read_paint hn] at hw
      have heq := hs.project hq' hx (hw ⟨q,hq',rfl,D,hD,hsub,hq⟩)
      exact hD.unique hC ⟨paint n x,heq ▸ hq,hxc⟩ hj
    refine ⟨x,hx,rfl,C,⟨hC,interior K,isOpen_interior,hK,?_⟩,hH,hxc⟩
    intro D hD hsub
    obtain ⟨z,hz⟩ := (CycleQuestion.sphere_orbit.mp hD).1.isConnected.nonempty
    exact (interior_subset (hsub hz)).2 D hD (fun _ h => (interior_subset (hsub h)).1) hz
  rintro ⟨x,hx,rfl,C,⟨hC,U,hU,hCU,his⟩,hH,hxc⟩
  refine ⟨⟨x,hx,rfl,C,hC,hH,hxc⟩,?_⟩
  have hnear := shadow hn hr hj hs hC hxc hxc (mem_image_of_mem _ hx) hU hCU univ_mem
  have hnav := (SphereCycles.paint_continuous n).continuousAt.tendsto.eventually hnear
  filter_upwards [hs.abscissa hx hnav] with v hv
  rintro ⟨z,hz,he,D,hD,_,hm⟩
  obtain ⟨p,hp,_,hh⟩ := hv z hz he D hD hm
  have heq := his D hD (hh (single hn ht hreg hs hD hp ⟨hm,mem_image_of_mem _ hz⟩))
  have hj' := single hn ht hreg hs hC ⟨heq ▸ hm,mem_image_of_mem _ hz⟩ ⟨hxc,mem_image_of_mem _ hx⟩
  exact he.symm.trans (congrArg Prod.fst (SphereCycles.paint_injective hn hj'))

variable {A B : Type} {V : A × Space → Space} {W : Set (A × Plane)} {R : Set ((B × A) × Space)}

theorem fixed (hn : n ∈ sphere) (b : B) (a : A) (ht : Sphere.Tangent (fun z => V (a,z)))
    (hreg : ∀ m ∈ sphere, ContDiff ℝ 1 (chartField m (fun z => V (a,z))))
    (hs : Cycles.Section (chartField n (fun z => V (a,z))) (fibre W a)) :
    ((b,a),u,u) ∈ LocalCycles.graph V sphere sphere (fromChart n) W R ↔
      mark (fun z => V (a,z)) n (fibre W a) (fibre R (b,a)) u := by
  refine ⟨GlobalSections.global_fixed_orbit b a u hs.project,?_⟩
  rintro ⟨x,hx,he,C,hc,hh,hm⟩
  obtain ⟨T,η,hη,he'⟩ := hc.circuit ht hreg hm
  refine ⟨x,x,hx,hx,he,he,T,η,⟨hη.seg.lt,hη.seg.deriv,hη.seg.regular,?_,hη.seg.surface⟩,
    hη.start,hη.stop,fun _ hh' => hh (he' ▸ mem_image_of_mem _ hh')⟩
  intro t h
  have hp : η t ∈ C := he' ▸ mem_image_of_mem _ (Ioo_subset_Icc_self h)
  exact ⟨hc.2 hp,fun hk => hη.seg.inside t h (single hn ht hreg hs hc ⟨hp,hk⟩ ⟨hm,mem_image_of_mem _ hx⟩)⟩

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {U : Set (ℝ → ℝ)}

theorem whole (hL : Interprets sourceAtoms (expanded U)) (hn : n ∈ sphere)
    (hr : ∀ a, ContDiff ℝ 1 (fun z => V (a,z))) (hp : COne.Spherical.ProjectedData V)
    (hreg : ∀ a m, m ∈ sphere → ContDiff ℝ 1 (chartField m (fun z => V (a,z))))
    (hw : Definable sourceAtoms W)
    (hs : ∀ a, Cycles.Section (chartField n (fun z => V (a,z))) (fibre W a)) :
    Detects (expanded U) V sphere sphere (fromChart n) (fun a => chartVelocity n (fun z => V (a,z))) W ∧
      LocalCycles.Tests (expanded U) V sphere sphere (fromChart n) W := by
  have htest : LocalCycles.Tests (expanded U) V sphere sphere (fromChart n) W := by
    intro B _ _ _ R hR
    refine ⟨names (GlobalSections.spherical_graph hp hn hw (fun a => (hs a).connected) (hR.definable hL)),
      fun b a u v w => GlobalSections.unique_return hp hn b a u v w (hs a).project,?_,?_⟩
    · intro b a u
      rw [fixed hn b a (hp.tangent a) (hreg a) (hs a)]
      constructor
      · rintro ⟨x,hx,he,C,hc,hh,hm⟩
        exact ⟨x,hx,he,C,hc,hc.2,hh,hm⟩
      rintro ⟨x,hx,he,C,hc,_,hh,hm⟩
      exact ⟨x,hx,he,C,hc,hh,hm⟩
    rintro b a ⟨H,hH,he⟩ u
    have hsub (C : Set Space) (hc : C ⊆ sphere) : C ⊆ fibre R (b,a) ↔ C ⊆ H :=
      ⟨fun hh z hz => (he ▸ (show z ∈ sphere ∩ fibre R (b,a) from ⟨hc hz,hh hz⟩)).2,
        fun hh z hz => (he.symm ▸ (show z ∈ sphere ∩ H from ⟨hc hz,hh hz⟩)).2⟩
    have hf (v) : ((b,a),v,v) ∈ LocalCycles.graph V sphere sphere (fromChart n) W R ↔
        mark (fun z => V (a,z)) n (fibre W a) H v := by
      rw [fixed hn b a (hp.tangent a) (hreg a) (hs a)]
      exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        exists_congr fun C => and_congr_right fun hc => and_congr (hsub C hc.2) Iff.rfl
    simp only [IsolatedFixed,hf]
    rw [isolated_mark hn (hr a) (hp.tangent a) (hreg a) (hs a) hH]
    constructor
    · rintro ⟨x,hx,hx',C,hc,hh,hm⟩
      exact ⟨x,hx,hx',C,hc,hc.1.2,(hsub C hc.1.2).mpr hh,hm⟩
    rintro ⟨x,hx,hx',C,hc,_,hh,hm⟩
    exact ⟨x,hx,hx',C,hc,(hsub C hc.1.2).mp hh,hm⟩
  refine ⟨GlobalSections.detect hL hw ?_ ?_ htest,htest⟩
  · intro a
    rw [chartVelocity_eq hn]
    exact hs a
  exact fun a C hc => single hn (hp.tangent a) (hreg a) (hs a) hc

end Marks

section Curve

open Orders (Defined pure Map pure_interpretation)
open Filter Topology

/-- Every continuous graph over an open interval within this layer lies
in one full component. Local analytic coordinates on that component
therefore give analytic, transverse coordinates on the graph. -/
theorem graph_section {X : Plane → Plane} {D : Set Plane}
    (hs : ∀ x ∈ D, Cycles.Section X (connectedComponentIn D x))
    {I : Set ℝ} (ho : IsOpen I) (hi : I.OrdConnected) {f : ℝ → ℝ}
    (hf : ContinuousOn f I) (hm : ∀ t ∈ I, (t,f t) ∈ D) :
    Cycles.Section X ((fun t => (t,f t)) '' I) := by
  let g := fun t => (t,f t)
  have hpre : IsPreconnected (g '' I) := hi.isPreconnected.image _ (continuousOn_id.prodMk hf)
  have han (t) (ht : t ∈ I) : AnalyticAt ℝ g t ∧ Dulac.det (X (g t)) (deriv g t) ≠ 0 := by
    let E := connectedComponentIn D (g t)
    have hsub : g '' I ⊆ E :=
      hpre.subset_connectedComponentIn (mem_image_of_mem _ ht) (image_subset_iff.mpr hm)
    have hE : Cycles.Section X E := hs _ (hm t ht)
    obtain ⟨p,hp,_,hnear,hd⟩ := hE.parameter (hsub (mem_image_of_mem g ht))
    have he : g =ᶠ[𝓝 t] p := by
      filter_upwards [ho.mem_nhds ht,hnear] with u hu hh
      exact hE.project (hsub (mem_image_of_mem _ hu)) hh.1 hh.2.symm
    exact ⟨hp.congr he.symm,by rw [he.deriv_eq]; exact hd⟩
  refine ⟨I,g,ho,hi,fun t h => (han t h).1,fun _ _ _ _ h => h,rfl,fun t h => ⟨?_,(han t h).2⟩⟩
  have he : (deriv g t).1 = 1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (han t h).1.differentiableAt.hasDerivAt).unique (hasDerivAt_id' t)
  rw [he]
  exact zero_lt_one

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {X : A × Plane → Plane} {D : Set (A × Plane)}

theorem graph_net (hX : Map pure X) (hc : ∀ a, Continuous (fun z => X (a,z)))
    (hs : ∀ a x, x ∈ fibre D a → Cycles.Section (fun z => X (a,z)) (connectedComponentIn (fibre D a) x))
    {f : A × ℝ → ℝ} (hf : Map pure f) {U : Set (A × ℝ)} (hu : Defined pure U)
    (hm : sheet f U ⊆ D) : Nonempty (Net X (sheet f U)) := by
  let G := U ∩ Orders.diffSet f
  let T := {w : A × ℝ | w.2 ∈ interior (fibre G w.1)}
  have hg : Defined pure G := hu.inter hf.diffSet
  have ht : Defined pure T := hg.slice_interior
  have hsub (a) : fibre T a ⊆ fibre G a := by
    change interior (fibre G a) ⊆ fibre G a
    exact interior_subset
  obtain ⟨K⟩ := sheets (X := X) hf ht (fun a => (show IsOpen (interior (fibre G a)) from isOpen_interior)) (fun a I hI ho hi =>
    graph_section (hs a) ho hi (fun t h =>
      (show DifferentiableAt ℝ (fun z => f (a,z)) t from (hsub a (hI h)).2).continuousAt.continuousWithinAt)
      (fun t h => hm (show (a,t,f (a,t)) ∈ sheet f U from ⟨(hsub a (hI h)).1,rfl⟩)))
  have he (a) : (fibre (U \ T) a).Finite := by
    apply ((COne.diffSet_cofinite source_tests (hf.source pure_interpretation) a).union
      (COne.finite_rim source_tests (hg.source pure_interpretation) a)).subset
    rintro x ⟨hx,hx'⟩
    by_cases h : (a,x) ∈ Orders.diffSet f
    · exact .inr ⟨⟨hx,h⟩,hx'⟩
    exact .inl h
  have hr (w) (hw : w ∈ sheet f (U \ T)) : X w ≠ 0 := by
    have hx : w.2 ∈ fibre D w.1 := hm ⟨hw.1.1,hw.2⟩
    obtain ⟨p,_,_,_,hd⟩ := (hs _ _ hx).parameter (mem_connectedComponentIn hx)
    intro h
    apply hd
    change Dulac.det (X w) _ = 0
    simp [h,Dulac.det]
  obtain ⟨L⟩ := exceptional hX hc hf (hu.diff ht) he hr
  refine ⟨⟨K.Index ⊕ L.Index,Sum.elim K.W L.W,?_,?_,?_⟩⟩
  · rintro (i|i)
    · exact K.named i
    exact L.named i
  · rintro (i|i)
    · exact K.transverse i
    exact L.transverse i
  rintro w ⟨hw,hw'⟩
  by_cases hp : (w.1,w.2.1) ∈ T
  · obtain ⟨i,hi⟩ := K.covers w ⟨hp,hw'⟩
    exact ⟨.inl i,hi⟩
  obtain ⟨i,hi⟩ := L.covers w ⟨⟨hw,hp⟩,hw'⟩
  exact ⟨.inr i,hi⟩

theorem layer_net (hX : Map pure X) (hc : ∀ a, Continuous (fun z => X (a,z))) (hd : Defined pure D)
    (hs : ∀ a x, x ∈ fibre D a → Cycles.Section (fun z => X (a,z)) (connectedComponentIn (fibre D a) x)) :
    Nonempty (Net X D) := by
  let Z := COne.heights D
  have hz : Defined pure Z := by
    let p := Map.var (L := pure) (X := (A × ℝ) × ℝ)
    exact (p.fst.fst.pair (p.fst.snd.pair p.snd)).test hd
  have hfin (p : A × ℝ) : (fibre Z p).Finite := by
    obtain ⟨Q⟩ := pieces source_tests (hd.source pure_interpretation)
    let _ := Q.finite
    let J := fun i => {y : ℝ | (p.1,p.2,y) ∈ Q.piece i}
    have hj (i) : (J i).Subsingleton := by
      have hh : fibre (Q.piece i) p.1 ⊆ fibre D p.1 := fun x hx => (Q.cover _).mpr ⟨i,hx⟩
      intro x hx y hy
      have hm : (p.2,x) ∈ fibre (Q.piece i) p.1 := hx
      have hn := (Q.conn i p.1).subset_connectedComponentIn hm hh
      exact congrArg Prod.snd ((hs _ _ (hh hm)).project (hn hm) (hn (show (p.2,y) ∈ fibre (Q.piece i) p.1 from hy)) rfl)
    apply (finite_iUnion (fun i => (hj i).finite)).subset
    intro y hy
    obtain ⟨i,hi⟩ := (Q.cover (p.1,p.2,y)).mp hy
    exact mem_iUnion_of_mem i hi
  obtain ⟨n,f,hf,hh⟩ := enumerate hz hfin
  let U := fun i => {p : A × ℝ | (p,f i p) ∈ Z}
  have h (i) : Nonempty (Net X (sheet (f i) (U i))) := by
    apply graph_net hX hc hs (hf i) ((Map.var.pair (hf i)).test hz)
    rintro ⟨a,x,y⟩ ⟨hx,hy⟩
    change f i (a,x) = y at hy
    subst y
    exact hx
  apply collect h
  rintro ⟨a,x,y⟩ hp
  obtain ⟨i,hi⟩ := hh (a,x) y hp
  exact ⟨i,by change (a,x,f i (a,x)) ∈ D; rwa [hi],hi⟩

end Curve

section Layers

open Orders (Defined pure Map)
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {X : A × Plane → Plane}

/-- Velocity jets find at least one layer on each orbit. Only the
layer, never the orbit relation, enters the section construction. -/
theorem layers (h : Cycles.Global X) (hv : Map pure X) :
    ∃ (m : ℕ) (W : Fin m → Set (A × Plane)),
      (∀ i, Defined pure (W i) ∧ ∀ a, Cycles.Section (fun z => X (a,z)) (fibre (W i) a)) ∧
      ∀ a C, Dulac.IsPeriodicOrbit (fun z => X (a,z)) C → ∃ i, (C ∩ fibre (W i) a).Nonempty := by
  classical
  obtain ⟨d,hd⟩ := Cycles.hits_layer (O := univ) h.analytic h.named
  let D (i : Fin d) := Cycles.layer X univ i.val
  have hn (i) : Nonempty (Net X (D i)) := layer_net hv (fun a => (h.regular a).continuous)
    (layer_named h hv i.val) (fun a _ hz => Cycles.component_section isOpen_univ (h.regular a).continuous
      (Recovery.analytic_jet h.analytic i.val a) hz)
  obtain ⟨K⟩ := collect (D := ⋃ i, D i) hn (fun _ h => mem_iUnion.mp h)
  let _ := Fintype.ofFinite K.Index
  let e := Fintype.equivFin K.Index
  refine ⟨_,K.W ∘ e.symm,fun i => ⟨K.named _,K.transverse _⟩,fun a C hc => ?_⟩
  obtain ⟨i,z,hz,hi⟩ := hd a C hc (subset_univ _)
  obtain ⟨j,hj⟩ := K.covers (a,z) (mem_iUnion_of_mem i hi)
  refine ⟨e j,z,hz,?_⟩
  rw [Function.comp_apply,e.symm_apply_apply]
  exact hj

end Layers

section Planar

open CycleQuestion (Orbit LimitCycle IsolatedFixed sectionImage transition Detects)
open FamilyQuestion (expanded names)
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {W : Set (A × Plane)} {U : Set (ℝ → ℝ)}

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem full_iff (a : A) (u v : ℝ) : (a,u,v) ∈ transition V univ univ id W ↔
    (((0:ℝ),a),u,v) ∈ LocalCycles.graph V univ univ id W univ := by
  constructor
  · rintro ⟨x,y,hx,hy,hu,hv,T,η,hs,h₀,h₁⟩
    exact ⟨x,y,hx,hy,hu,hv,T,η,hs,h₀,h₁,fun _ _ => mem_univ _⟩
  rintro ⟨x,y,hx,hy,hu,hv,T,η,hs,h₀,h₁,_⟩
  exact ⟨x,y,hx,hy,hu,hv,T,η,hs,h₀,h₁⟩

theorem detect (hL : Interprets sourceAtoms (expanded U)) (hw : Definable sourceAtoms W)
    (ht : ∀ a, Cycles.Section (fun z => V (a,z)) (fibre W a))
    (ho : ∀ a C, Orbit univ (fun z => V (a,z)) C → (C ∩ sectionImage id W a).Subsingleton)
    (hs : LocalCycles.Tests (expanded U) V univ univ id W) :
    Detects (expanded U) V univ univ id (fun a z => V (a,z)) W := by
  have hf : Names (expanded U) (univ : Set ((ℝ × A) × Plane)) := names .full
  obtain ⟨hg,hu,hp,hi⟩ := hs ℝ univ hf.given
  let q := DefMap.var (T := sourceAtoms) (X := A × ℝ × ℝ)
  have hd : Definable sourceAtoms (transition V univ univ id W) := by
    convert (((DefMap.const (0:ℝ)).pair q.fst).pair q.snd).test (hg.given.definable hL) using 1
    exact Set.ext fun ⟨a,u,v⟩ => full_iff a u v
  refine ⟨names hw,names hd,ht,fun a u v w hv hw => hu 0 a u v w ((full_iff a u v).mp hv)
    ((full_iff a u w).mp hw),fun a C hc _ => ho a C hc,?_,?_⟩
  · intro a u
    rw [full_iff,hp]
    simp only [show fibre univ ((0:ℝ),a) = (univ:Set Plane) from rfl,subset_univ,true_and]
  intro a u
  have he := hi (0:ℝ) a ⟨univ,isOpen_univ,rfl⟩ u
  simpa only [IsolatedFixed,full_iff,show fibre univ ((0:ℝ),a) = (univ:Set Plane) from rfl,
    subset_univ,true_and] using he


theorem planar (hL : Interprets sourceAtoms (expanded U)) (k : ℕ) : Planar (expanded U) k := by
  let h := LocalCycles.plane_view k
  obtain ⟨m,W,hW,hc⟩ := layers h.field (plane_map k)
  refine ⟨m,W,fun i => ?_,fun a C ho => hc a C ho.1⟩
  obtain ⟨hw,hs⟩ := hW i
  have hw' := hw.source Orders.pure_interpretation
  have htest : LocalCycles.Tests (expanded U) (CycleQuestion.plane k) univ univ id (W i) := by
    intro B _ _ _ R hR
    have hr (a) : COne.Regular (fun z => CycleQuestion.plane k (a,z)) :=
      fun _ _ => (CycleQuestion.polynomial_regular k a).contDiffAt
    exact ⟨names (h.named hw' (hR.definable hL) hs),
      fun b a u v w => GlobalSections.plane_single hr b a u v w (hs a).project,
      fun b a u => h.fixed b a u (hs a),fun b a ho u => h.isolated b a u (hs a) ho⟩
  refine ⟨hw,detect hL hw' hs ?_ htest,htest⟩
  intro a C hC
  rw [sectionImage,image_id]
  exact (hs a).single (CycleQuestion.polynomial_regular k a) hC.1

end Planar

section Proof

open FamilyQuestion (expanded)
variable {U : Set (ℝ → ℝ)}

theorem spherical (hL : Interprets sourceAtoms (expanded U)) (k : ℕ) : Spherical (expanded U) k := by
  classical
  let V := CycleQuestion.compactified k
  have h : SphereCycles.System V univ := SphereCycles.poincare_system k
  have hr (a) : ContDiff ℝ 1 (fun z => V (a,z)) :=
    contDiff_iff_contDiffAt.mpr fun z =>
      ((Sphere.Poincare.analytic_field k (a,z)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).contDiffAt
  have hg (n) (hn : n ∈ sphere) : Cycles.Global (SphereCycles.single n V) := by
    have hp := h.charts.pullback ((DefMap.var (X := CycleQuestion.Data k)).pair (DefMap.const n))
    convert hp using 1
    funext ⟨a,z⟩
    exact (congrFun (SphereCycles.System.eq (V := V) (mem_univ a) hn) z).symm
  obtain ⟨F,hF,hh⟩ := h.frames
  have hl (n : F) := layers (hg n (hF n.property)) (chart_map n k)
  choose m W hw hit using hl
  let J := Σ n : F, Fin (m n)
  let e := Fintype.equivFin J
  let frame (j : J) : Space := j.1
  let wall (j : J) := W j.1 j.2
  refine ⟨_,frame ∘ e.symm,wall ∘ e.symm,fun i => ?_,fun a C hc => ?_⟩
  · let j := e.symm i
    have hs := hw j.1 j.2
    have hn := hF j.1.property
    exact ⟨hn,hs.1,whole hL hn hr (SurfaceQuestion.coefficients k)
      (fun a n h' => (hg n h').regular a) (hs.1.source Orders.pure_interpretation) hs.2⟩
  have hC := CycleQuestion.sphere_orbit.mp hc
  obtain ⟨n,hn,hp⟩ := hh a (mem_univ a) C hC
  let i : F := ⟨n,hn⟩
  obtain ⟨j,x,hx,hwx⟩ := hit i a (Sphere.read n '' C) (hC.read (hF hn) hp)
  have he := SphereCycles.image_read (hF hn) (hC.visible hp)
  refine ⟨e ⟨i,j⟩,?_⟩
  simp only [Function.comp_apply,e.symm_apply_apply]
  exact ⟨fromChart n x,he ▸ mem_image_of_mem _ hx,x,hwx,rfl⟩

/-- Polynomial sections are jointly semialgebraic and fibrewise
analytic. The graphs of their returns use the common expansion. -/
theorem polynomial (hL : Interprets sourceAtoms (expanded U)) : Polynomial (expanded U) :=
  fun k => ⟨planar hL k,spherical hL k⟩

end Proof

end Speissegger.AlgebraicSections
