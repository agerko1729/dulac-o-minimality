module

public import DulacOmin.TangentPaths
public import DulacOmin.EndpointsCompact
public import DulacOmin.FamiliesComponents

@[expose] public section

/-!
# Keeping a whole component on one trajectory

A finite number of transverse values suffices in a flow box. If
infinitely many occur in one projected test, differentiation of a
local choice at just one point contradicts tangency. This local
argument avoids constructing a global path of auxiliary witnesses.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge
namespace DulacOmin.Monotone

/-- Only a single point of differentiability in a local section is needed. -/
def DifferentiableChoice (T : Set Atom) : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set (ℝ × X)}, Definable T S → (Prod.fst '' S).Infinite →
    ∃ t : ℝ, ∃ f : ℝ → X, DifferentiableAt ℝ f t ∧ ∀ᶠ r in 𝓝 t, (r, f r) ∈ S

variable {T : Set Atom} {V : Plane → Plane} {W S : Set Plane}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

def CurvesTangent (V : Plane → Plane) (R : Set (Plane × Z)) : Prop :=
  ∀ (u : ℝ → Plane) (z : ℝ → Z) (t : ℝ),
    DifferentiableAt ℝ u t → DifferentiableAt ℝ z t →
    (∀ᶠ s in 𝓝 t, (u s, z s) ∈ R) → ∃ r : ℝ, HasDerivAt u (r • V (u t)) t

theorem finite_transverse (hchoice : DifferentiableChoice T)
    {R : Set (Plane × Z)} (hR : Definable T R) (htan : CurvesTangent V R)
    {ξ : Plane → ℝ} (hd : DefMap T W ξ)
    (hξ : ∀ x ∈ W, DifferentiableAt ℝ ξ x ∧ fderiv ℝ ξ x (V x) = 0) :
    (ξ '' (W ∩ Prod.fst '' R)).Finite := by
  let L := {w : ℝ × Plane × Z | (w.2.1, w.1) ∈ graphOn W ξ ∧ w.2 ∈ R}
  have hL : Definable T L := by
    let k := DefMap.var (T := T) (X := ℝ × Plane × Z)
    exact ((k.snd.fst.pair k.fst).test hd.graph).inter (k.snd.test hR)
  have he : ξ '' (W ∩ Prod.fst '' R) ⊆ Prod.fst '' L := by
    rintro _ ⟨_, ⟨hw, q, hq, rfl⟩, rfl⟩
    exact ⟨(ξ q.1, q), ⟨⟨hw, rfl⟩, hq⟩, rfl⟩
  by_contra h
  obtain ⟨t, f, hf, hg⟩ := hchoice hL (Set.Infinite.mono he h)
  let u := fun s => (f s).1
  let z := fun s => (f s).2
  obtain ⟨r, hr⟩ := htan u z t hf.fst hf.snd (hg.mono fun _ h => h.2)
  obtain ⟨hw, hz⟩ := hξ (u t) hg.self_of_nhds.1.1
  have h' := hw.hasFDerivAt.comp_hasDerivAt t hr
  rw [map_smul, hz, smul_zero] at h'
  have hh : (ξ ∘ u) =ᶠ[𝓝 t] id := hg.mono fun _ h => h.1.2
  exact zero_ne_one (h'.unique ((hasDerivAt_id t).congr_of_eventuallyEq hh))

variable {ι : Type} [Finite ι] (A : ι → FiniteSpace)
  (R : ∀ i, Set (Plane × (A i).X))

theorem sameLeaf_near (hchoice : DifferentiableChoice T) (hc : ComponentTheorem T)
    (hv : AnalyticOnNhd ℝ V univ) (hn : ∀ x ∈ S, V x ≠ 0)
    (hS : Definable T S) (hR : ∀ i, Definable T (R i))
    (he : ∀ x ∈ S, ∃ i z, (x, z) ∈ R i) (ht : ∀ i, CurvesTangent V (R i))
    {x : Plane} (hx : x ∈ S) : ∀ᶠ y in 𝓝[S] x, Tangency.SameLeaf V S x y := by
  obtain ⟨B⟩ := Holonomy.box hv (hn x hx)
  let time := fun y => (B.coord y).2
  have htime : time x ∈ Ioo (-B.δ) (0 + B.δ) := by
    change (B.coord x).2 ∈ _
    rw [B.zero]
    simpa using B.pos
  let good := {y | AnalyticAt ℝ B.coord y ∧ B.flow (B.coord y) = y ∧
    time y ∈ Ioo (-B.δ) (0 + B.δ) ∧ AnalyticAt ℝ B.ξ y ∧ fderiv ℝ B.ξ y (V y) = 0}
  have hg : good ∈ 𝓝 x := B.analytic.eventually_analyticAt.and
    (B.right.and ((B.analytic.continuousAt.snd.eventually (isOpen_Ioo.eventually_mem htime)).and
      (Tangency.box_field B)))
  obtain ⟨D, hxD, _, hk, hs, ⟨C⟩⟩ := small_chart (T := T) hg
  have hξ : AnalyticOnNhd ℝ B.ξ (closure D.U) := fun _ h => (hs h).2.2.2.1
  have hd : DefMap T D.U B.ξ := C.graph (hξ.mono subset_closure) (Code.compact D.isOpen hk hξ)
  let U := D.U ∩ S
  have hU : Definable T U := hd.domain.inter hS
  have hm : x ∈ U := ⟨hxD, hx⟩
  have hf : (B.ξ '' U).Finite := by
    have h (i) := finite_transverse hchoice (hR i) (ht i) hd
      (fun y hy => ⟨(hξ _ (subset_closure hy)).differentiableAt, (hs (subset_closure hy)).2.2.2.2⟩)
    apply (Set.finite_iUnion h).subset
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, z, hz⟩ := he y hy.2
    exact mem_iUnion_of_mem i ⟨y, ⟨hy.1, (y, z), hz, rfl⟩, rfl⟩
  let Q := connectedComponentIn U x
  have hQ : IsPreconnected Q := isPreconnected_connectedComponentIn
  have hsub : Q ⊆ U := connectedComponentIn_subset _ _
  have hxQ : x ∈ Q := mem_connectedComponentIn hm
  have hq : ContinuousOn B.coord Q := fun y hy =>
    (hs (subset_closure (hsub hy).1)).1.continuousAt.continuousWithinAt
  have hu (y) (hy : y ∈ Q) : y ∈ S ∧ time y ∈ Ioo (-B.δ) (0 + B.δ) ∧ B.flow (0, time y) = y := by
    have hgood := hs (subset_closure (hsub hy).1)
    have hz : B.ξ y = B.ξ x := by
      by_contra hne
      have hinf := (hQ.image B.ξ hq.fst).infinite_of_nontrivial
        ⟨B.ξ y, ⟨y, hy, rfl⟩, B.ξ x, ⟨x, hxQ, rfl⟩, hne⟩
      exact hinf (hf.subset (image_mono hsub))
    have hp : (0, time y) = B.coord y := Prod.ext (hz.trans B.ξ₀).symm rfl
    exact ⟨(hsub hy).2, hgood.2.2.1, (congrArg B.flow hp).trans hgood.2.1⟩
  have hne := eventually_nhdsWithin_iff.mp (component_near (hc hU).1 hm)
  filter_upwards [hne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (D.isOpen.eventually_mem hxD).filter_mono nhdsWithin_le_nhds] with y hy hS' hD'
  exact Tangency.same_in_box (u := id) B hQ hq.snd hu hxQ (hy ⟨hD', hS'⟩)

theorem sameLeaf_component (hchoice : DifferentiableChoice T) (hc : ComponentTheorem T)
    (hv : AnalyticOnNhd ℝ V univ) (hn : ∀ x ∈ S, V x ≠ 0)
    (hS : Definable T S) (hR : ∀ i, Definable T (R i))
    (he : ∀ x ∈ S, ∃ i z, (x, z) ∈ R i) (ht : ∀ i, CurvesTangent V (R i))
    {x y : Plane} (hxy : y ∈ connectedComponentIn S x) : Tangency.SameLeaf V S x y := by
  let Q := connectedComponentIn S x
  have hsub : Q ⊆ S := connectedComponentIn_subset _ _
  have hx : x ∈ Q := by
    by_cases hx : x ∈ S
    · exact mem_connectedComponentIn hx
    rw [connectedComponentIn_eq_empty hx] at hxy
    exact hxy.elim
  have : PreconnectedSpace Q :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  let f : Q → Prop := fun q => Tangency.SameLeaf V S x q
  have hloc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro q
    have hk : Tendsto (fun v : Q => (v : Plane)) (𝓝 q) (𝓝[S] q.val) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨continuous_subtype_val.continuousAt, .of_forall fun v => hsub v.property⟩
    filter_upwards [hk.eventually (sameLeaf_near A R hchoice hc hv hn hS hR he ht
      (hsub q.property))] with v hv'
    exact propext ⟨fun h => Tangency.SameLeaf.trans h hv'.symm hv,
      fun h => Tangency.SameLeaf.trans h hv' hv⟩
  exact (hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hxy⟩).mp (.inl rfl)

end DulacOmin.Monotone
