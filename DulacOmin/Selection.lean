module

public import DulacOmin.FamilyCover
public import DulacOmin.FamiliesComponents
public import DulacOmin.Complement

@[expose] public section

/-!
# Geometric consequences of the complement theorem

This file derives finite definable components, uniform definability of the
component relation in families, and a local differentiable section over
some point of every infinite unary projection. The last argument follows
the use of Maxwell's selection and smoothness theorems in Chernikov's
`Wilkie27CriticalValues.lean`.
-/

noncomputable section
open Set Filter Topology Wilkie Hilbert16.Interior.Bridge

namespace DulacOmin

variable {P X : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {T : Set Atom}

theorem pieces (ht : Tests T) {S : Set (P × X)} (hs : Definable T S) :
    Nonempty (Pieces T S) :=
  pieces_of_covers (weak_structure ht) (complemented ht)
    (Wilkie.bounded_covers (smooth_family T) (uniform_fibers ht)) hs

theorem family_components (ht : Tests T) {S : Set (P × X)} (hs : Definable T S) :
    Definable T {z : P × X × X |
      z.2.2 ∈ connectedComponentIn {x | (z.1,x) ∈ S} z.2.1} := by
  obtain ⟨K⟩ := pieces ht hs
  exact K.relation hs

theorem family_bound (ht : Tests T) {S : Set (P × X)} (hs : Definable T S) :
    ∃ N : ℕ, ∀ p, (connectedComponentIn (sliceAt S p) '' sliceAt S p).encard ≤ N := by
  obtain ⟨K⟩ := pieces ht hs
  let _ := K.finite
  let _ := Fintype.ofFinite (Set K.Index)
  refine ⟨Fintype.card (Set K.Index), fun p => ?_⟩
  let f := fun J : Set K.Index => sliceAt S p ∩ K.group J p
  have inc : connectedComponentIn (sliceAt S p) '' sliceAt S p ⊆ f '' univ := by
    rintro _ ⟨x,_,rfl⟩
    obtain ⟨J,h,_⟩ := K.component_group p x
    exact ⟨J,mem_univ _,h.symm⟩
  simpa using (encard_mono inc).trans (encard_image_le f univ)

theorem component_theorem (ht : Tests T) : ComponentTheorem T := by
  intro X _ _ _ S hS
  let L := ContinuousLinearMap.snd ℝ ℝ X
  obtain ⟨K⟩ := pieces ht (hS.pull L)
  refine ⟨K.finite_components 0, fun x _ => ?_⟩
  let f := (DefMap.const (T := T) (X := X) (0 : ℝ)).pair ((DefMap.const x).pair DefMap.var)
  exact f.test (K.relation (hS.pull L))

/-- An infinite projection contains a base point with a differentiable local
selection. The implicit auxiliary variables are selected together. -/
theorem differentiable_choice (ht : Tests T) {S : Set (ℝ × X)} (hS : Definable T S)
    (hinf : (Prod.fst '' S).Infinite) :
    ∃ t : ℝ, ∃ f : ℝ → X, DifferentiableAt ℝ f t ∧ ∀ᶠ r in 𝓝 t, (r,f r) ∈ S := by
  have hC := weak_structure ht
  have h21 : CharbonnelTheorem21 (family T) := literalZeroSet_charbonnelClosure_theorem21
    (geometric T) (smooth T) (uniform_fibers ht)
  have h22 : CharbonnelTheorem22 (family T) := literalZeroSet_charbonnelClosure_theorem22
    (geometric T) (smooth T) (uniform_fibers ht)
  have hmem := literalZeroSet_charbonnelClosure_section5TraceMembership (geometric T) (smooth T)
  have hdecomp := oMinimal ht _ (hS.image (ContinuousLinearMap.fst ℝ ℝ X))
  have hint : (interior (Prod.fst '' S)).Nonempty := by
    by_contra h
    exact hinf (hdecomp.finite_of_interior_eq_empty (Set.not_nonempty_iff_eq_empty.mp h))
  let q := padDim X
  let L : RealEuclidean 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let K : ℝ →L[ℝ] RealEuclidean 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  have hKL (u : RealEuclidean 1) : K (L u) = u := funext fun i => by rw [Fin.eq_zero i]; rfl
  let dec := (L.comp (left 1 q)).prod ((unpad X).comp (right 1 q))
  have he (u : RealEuclidean 1) (v : RealEuclidean q) :
      dec (realEuclideanAppend u v) = (L u,unpad X v) := by
    change (L (left 1 q (realEuclideanAppend u v)),
      unpad X (right 1 q (realEuclideanAppend u v))) = _
    rw [left_append, right_append]
  let R := dec ⁻¹' S
  have hR : R ∈ family T (1+q) :=
    hS.interpret hC.toPositiveArityWeakSetStructure (complemented ht) (by omega) dec
  obtain ⟨t,ht'⟩ := hint
  have ho : IsOpen (L ⁻¹' interior (Prod.fst '' S)) := isOpen_interior.preimage L.continuous
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho (K t) ht'
  let B := Metric.ball (K t) r
  have hB : B ∈ family T 1 := hC.ws2_polynomialSign (by decide)
    (polynomialSignConstructible_ball (K t) hr)
  have hfull : MaxwellHasFullFibersOver B R := by
    intro u hu
    obtain ⟨⟨x,y⟩,hxy,hx⟩ := interior_subset (hball hu)
    refine ⟨pad X y, ?_⟩
    change dec (realEuclideanAppend u (pad X y)) ∈ S
    rw [he,unpad_pad,← hx]
    exact hxy
  have hq : 0 < q := by unfold q padDim; omega
  obtain ⟨s⟩ := (maxwellContinuousWeakSelection_of_theorem21 hC h21)
    (by decide) hq Metric.isOpen_ball ⟨K t,Metric.mem_ball_self hr⟩ hB hR hfull
  obtain ⟨A,hA,_,hemp,hsm⟩ := (maxwellAlmostEverywhereSmoothness_of_charbonnel hC hmem h21 h22)
    1 (by decide) hq s.U s.phi s.U_open s.U_mem s.graph_mem
  have hn : ¬ s.U ⊆ A := by
    intro hh
    obtain ⟨y,hy⟩ := s.U_nonempty
    simpa [hemp] using s.U_open.subset_interior_iff.mpr hh hy
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hn
  have hd : DifferentiableAt ℝ s.phi (K (L y)) := by
    rw [hKL]
    exact (hsm.contDiffAt ((s.U_open.sdiff hA).mem_nhds ⟨hy,hy'⟩)).differentiableAt (by norm_num)
  refine ⟨L y, fun u => unpad X (s.phi (K u)),
    (unpad X).differentiableAt.comp _ (hd.comp _ K.differentiableAt), ?_⟩
  have hz : K (L y) ∈ s.U := by rwa [hKL]
  filter_upwards [K.continuous.continuousAt (s.U_open.mem_nhds hz)] with u hu
  have hm := s.graph_subset
    ((realEuclideanAppend_mem_maxwellFunctionGraph_iff s.U s.phi (K u) (s.phi (K u))).mpr ⟨hu,rfl⟩)
  change dec (realEuclideanAppend (K u) (s.phi (K u))) ∈ S at hm
  rw [he] at hm
  exact hm

end DulacOmin
