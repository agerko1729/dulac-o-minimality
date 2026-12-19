module

public import JointSections
public import Speissegger.COne.Conclusions
public import Speissegger.Correspondence.Smooth

/-!
# Outgoing cells for globally subanalytic C¹ families

The time parametrization need not be definable. On a short arc in
a visible chart use the displacement along a nonvanishing velocity
coordinate, multiplied by the initial velocity in that coordinate.
This label is positive, tends to zero and distinguishes endpoints.
Monotone passage definability makes the cell tests on labels definable.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Strata.Family
open Question
open FamilyQuestion (Given restrictedField)
open DulacOmin
set_option autoImplicit false

private def reachable (V : Plane → Plane) (l : Plane →L[ℝ] ℝ) (x : Plane) :=
  {y | Dulac.Surface.Runs V {z | True ∧ l (V z) ≠ 0} x y}

private theorem coordinate_injective {V : Plane → Plane} {l : Plane →L[ℝ] ℝ} {x : Plane}
    (hr : ∀ z, ContDiffAt ℝ 1 V z) : InjOn l (reachable V l x) := by
  rintro y ⟨s,f,hs,hf₀,rfl,hf⟩ z ⟨t,g,ht,hg₀,rfl,hg⟩ he
  let S := {z | True ∧ l (V z) ≠ 0}
  have hne {x y : Plane} (h : Dulac.Surface.Runs V S x y) : l x ≠ l y := by
    have hh := (Speissegger.COne.forward_sign h
      (fun z _ => (hr z).continuousAt.continuousWithinAt) l (fun _ h => h.2)).1
    intro eq
    simp [eq] at hh
  have eq : EqOn f g (Icc 0 (min s t)) := Speissegger.COne.Solution.unique
    (X := V) (fun u hu => ⟨(hf u (Icc_subset_Icc_right (min_le_left ..) hu)).1,hr _⟩)
    (fun u hu => ⟨(hg u (Icc_subset_Icc_right (min_le_right ..) hu)).1,hr _⟩)
    (hf₀.trans hg₀.symm)
  rcases lt_trichotomy s t with h | rfl | h
  · have hh := eq ⟨hs.le,le_min le_rfl h.le⟩
    rw [hh] at he
    exact (hne (Cone.subarc h fun u hu => hg u ⟨hs.le.trans hu.1,hu.2⟩) he).elim
  · exact eq ⟨hs.le,le_min le_rfl le_rfl⟩
  have hh := eq ⟨ht.le,le_min h.le le_rfl⟩
  rw [← hh] at he
  exact (hne (Cone.subarc h fun u hu => hf u ⟨ht.le.trans hu.1,hu.2⟩) he.symm).elim

private theorem choose_by_coordinate {V : Plane → Plane} {l : Plane →L[ℝ] ℝ} {x : Plane}
    (hr : ∀ z, ContDiffAt ℝ 1 V z) (hn : l (V x) ≠ 0)
    (hd : Definable sourceAtoms (reachable V l x))
    {F : Plane → Space} (hf : DefMap sourceAtoms univ F) (hs : ∀ z, F z ∈ sphere)
    {J : Set (Set Space)} (hj : Partition J sphere) (hJ : ∀ H ∈ J, Definable sourceAtoms H)
    {γ : ℝ → Plane} (h₀ : γ 0 = x) (hc : ContinuousAt γ 0)
    (hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ reachable V l x) :
    ∃ H ∈ J, ∀ᶠ t in 𝓝[>] (0 : ℝ), F (γ t) ∈ H := by
  let k := fun z => l (V x) * (l z - l x)
  have hpos (z) (hz : z ∈ reachable V l x) : 0 < k z :=
    (Speissegger.COne.forward_sign hz (fun y _ => (hr y).continuousAt.continuousWithinAt)
      l (fun _ h => h.2)).1
  have hi : InjOn k (reachable V l x) := by
    intro y hy z hz he
    exact coordinate_injective hr hy hz (sub_left_inj.mp (mul_left_cancel₀ hn he))
  have hk : DefMap sourceAtoms univ k :=
    (DefMap.const (l (V x))).smul ((DefMap.linear l).sub (DefMap.const (l x)))
  have hlim : Tendsto (fun t => k (γ t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hh : Continuous k := continuous_const.mul (l.continuous.sub continuous_const)
    have he : k (γ 0) = 0 := by simp [k,h₀]
    have h : Tendsto (fun t => k (γ t)) (𝓝[>] (0 : ℝ)) (𝓝 (k (γ 0))) :=
      (hh.continuousAt.comp hc).tendsto.mono_left nhdsWithin_le_nhds
    rwa [he] at h
  let _ := hj.1.to_subtype
  let S := fun H : J => reachable V l x ∩ F ⁻¹' H.val
  have ha : (0 : ℝ) ∈ closure (⋃ H, k '' S H) := by
    apply mem_closure_of_tendsto hlim
    filter_upwards [hm] with t ht
    obtain ⟨H,hH,hz⟩ := (show F (γ t) ∈ ⋃₀ J by rw [hj.2.1]; exact hs _)
    exact mem_iUnion_of_mem ⟨H,hH⟩ ⟨γ t,⟨ht,hz⟩,rfl⟩
  rw [closure_iUnion_of_finite] at ha
  obtain ⟨H,hH⟩ := mem_iUnion.mp ha
  have hdef : Definable sourceAtoms (k '' S H) :=
    (hk.restrict (hd.inter (hf.test (hJ _ H.property))) (subset_univ _)).image
  obtain ⟨r,hr',hsub⟩ := (oMinimal source_tests _ hdef).exists_Ioo_zero_subset
    (image_subset_iff.mpr fun z hz => hpos z hz.1) hH
  refine ⟨H.val,H.property,?_⟩
  filter_upwards [hm,hlim (Iio_mem_nhds hr')] with t ht hlt
  obtain ⟨z,⟨hz,hF⟩,he⟩ := hsub ⟨hpos _ ht,hlt⟩
  rwa [hi hz ht he] at hF

private theorem choose_chart {X : Space → Space} {J : Set (Set Space)}
    (hX : Sphere.Tangent X) (hj : Partition J sphere) (hJ : ∀ H ∈ J, Definable sourceAtoms H)
    (hr : ∀ n ∈ sphere, ∀ z, ContDiffAt ℝ 1 (Sphere.chartField n X) z)
    (hd : ∀ n ∈ sphere, ∀ i x,
      Definable sourceAtoms (reachable (Sphere.chartField n X) (Hilbert16.Geometry.axis i) x))
    {p : Space} (hp : p ∈ sphere) (hnz : X p ≠ 0) : ∃ H ∈ J, Enters X p H := by
  obtain ⟨n,hn,hvis⟩ := Sphere.exists_visible hp
  let V := Sphere.chartField n X
  let x := Sphere.read n p
  have hx : Sphere.paint n x = p := Sphere.paint_read hn hvis
  have hv : V x ≠ 0 := (Sphere.chart_regular hX hn x).mpr (hx.symm ▸ hnz)
  obtain ⟨i,hi⟩ : ∃ i, Hilbert16.Geometry.axis i (V x) ≠ 0 := by
    by_cases h : (V x).1 = 0
    · exact ⟨false,fun k => hv (Prod.ext h k)⟩
    exact ⟨true,h⟩
  let l := Hilbert16.Geometry.axis i
  obtain ⟨γ,h₀,ε,hε,hsol⟩ :=
    (hr n hn x).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hdγ : ∀ᶠ u in 𝓝 (0:ℝ), HasDerivAt γ (V (γ u)) u :=
    eventually_of_mem (Ioo_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right _ hε)) hsol
  have hc := hdγ.self_of_nhds.continuousAt
  have hvel : ContinuousAt (fun t => l (V (γ t))) 0 :=
    l.continuous.continuousAt.comp ((hr _ hn _).continuousAt.comp hc)
  have hval : l (V (γ 0)) ≠ 0 := by rw [h₀]; exact hi
  obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hdγ.and (hvel.eventually_ne hval))
  have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), γ t ∈ reachable V l x := by
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    refine ⟨t,γ,ht.1,h₀,rfl,fun u hu => ?_⟩
    obtain ⟨h₁,h₂⟩ := hab ⟨ha.trans_le hu.1,hu.2.trans_lt ht.2⟩
    exact ⟨h₁,True.intro,h₂⟩
  obtain ⟨H,hH,he⟩ := choose_by_coordinate (hr n hn) hi (hd n hn i x)
    (Sphere.paint_definable (DefMap.const n) DefMap.var) (fun z => (Sphere.paint_visible hn z).1)
    hj hJ h₀ hc hm
  obtain ⟨r,hr',hnear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine ⟨H,hH,min (b/2) r,lt_min (half_pos hb) hr',fun u => Sphere.paint n (γ u),
    (congrArg (Sphere.paint n) h₀).trans hx,?_,fun _ hu => hnear (Ioo_subset_Ioo_right (min_le_right ..) hu)⟩
  intro u hu
  obtain ⟨hd',hv'⟩ := hab
    ⟨ha.trans_le hu.1,(hu.2.trans (min_le_left ..)).trans_lt (half_lt_self hb)⟩
  have hne : V (γ u) ≠ 0 := fun he' => hv' (by rw [he',map_zero])
  exact ⟨Sphere.paint_deriv hn hX hd',(Sphere.chart_regular hX hn _).mp hne,
    (Sphere.paint_visible hn _).1⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {X : A × Space → Space} {m : ℕ} {W : Fin m → Set (A × Plane)} {g : A → Set Plane → Bool}

/-- Each member of a family on the whole sphere has definite outgoing
cells, including at the omitted pole. The open time interval may depend
on the initial point and the parameter. -/
theorem outgoing_smooth (hx : Given restrictedField (graph (univ ×ˢ sphere) X))
    (hr : FamilyQuestion.Spherical (univ ×ˢ sphere) X)
    (h : Uniform restrictedField (fun w => planeField (atParam X w.1) w.2) W g) (a : A) :
    Outgoing (atParam X a) (cells W a) (g a) := by
  let D : Set (A × Space) := univ ×ˢ sphere
  let Y := atParam X a
  have hreg : Speissegger.COne.Spherical.RegularDomain D X := ⟨hr.1,hr.2.1,hr.2.2⟩
  have ht : Sphere.Tangent Y := fun p hp => hr.2.2 a p hp ⟨mem_univ _,hp⟩
  have hs : Sphere.SmoothWithin sphere Y :=
    Sphere.SmoothWithin.of_charts fun n hn _ hz =>
      (hr.2.1 a n hn).contDiffAt ((hr.1 a n hn).mem_nhds ⟨mem_univ _,hz⟩)
  have hc (n) (hn : n ∈ sphere) (z) : ContDiffAt ℝ 1 (Sphere.chartField n Y) z :=
    hreg.chart a hn ⟨mem_univ _,(Sphere.paint_visible hn z).1⟩
  let J := insert {omitted} (interiors (cells W a))
  have hJ : ∀ H ∈ J, Definable sourceAtoms H := by
    rintro _ (rfl | ⟨B,⟨_,i,rfl⟩,rfl⟩)
    · exact (Region.point omitted).definable
    have hi := ((DefMap.const a).pair DefMap.var).test ((h.1 i).1.source interpreted)
    exact ((Sphere.embed_definable DefMap.var).restrict hi (subset_univ _)).image
  have hd (n) (hn : n ∈ sphere) (i : Bool) (x : Plane) :
      Definable sourceAtoms (reachable (Sphere.chartField n Y) (Hilbert16.Geometry.axis i) x) := by
    have he : (fun z => Sphere.projected univ (D.indicator X) ((a,n),z)) = Sphere.chartField n Y := by
      rw [Sphere.projected_eq (mem_univ a) hn]
      funext z
      have hz : (a,Sphere.paint n z) ∈ D := ⟨mem_univ _,(Sphere.paint_visible hn z).1⟩
      simp only [Sphere.chartField,indicator_of_mem hz]
      rfl
    rw [← he]
    have hp := Speissegger.COne.Spherical.projections hx.global hreg
    have hm := hp.monotone (DefMap.var (X := A × Space)) .full i
    exact ((DefMap.const (a,n)).pair ((DefMap.const x).pair DefMap.var)).test hm
  apply outgoing_of_enters ht (Sphere.radial_agrees Y) (fun p hp => hs p hp hp) (h.2 a)
  exact fun p hp hn => choose_chart ht (sphere_partition (h.2 a).1) hJ hc hd hp hn

end Speissegger.Strata.Family
