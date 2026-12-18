module
public import LeafChartFunction
public import LeafChartObstruction
public import Speissegger.Example.SaddleNode

/-! # Horizontal transport on a sphere, in the two independent charts -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.LeafChart
open Question
open Example (unit square lift_injective)
set_option autoImplicit false

theorem tangent (p : Space) (hp : p ∈ sphere) : dot p (horizontal p) = 0 := by
  have he : dot p (horizontal p) = (1-dot p p)*p.1.1 := by
    dsimp [dot,horizontal]
    ring
  change dot p p = 1 at hp
  rw [he,hp,sub_self,zero_mul]

theorem field_analytic : AnalyticField horizontal := by
  apply ambientField.intrinsic
  refine ⟨tangent,horizontal,fun _ _ => rfl,?_⟩
  intro s _
  have hx : AnalyticAt ℝ (fun s : Space => s.1.1) s := analyticAt_fst.comp analyticAt_fst
  have hy : AnalyticAt ℝ (fun s : Space => s.1.2) s := analyticAt_snd.comp analyticAt_fst
  have hd : AnalyticAt ℝ (fun s : Space => 1-s.2) s := analyticAt_const.sub analyticAt_snd
  exact ((hd.sub (hx.pow 2)).prod (hx.neg.mul hy)).prod (hx.mul hd)

theorem field_eq (z : Plane) : planeField horizontal z = (1,0) := by
  rw [Example.ordinary_velocity]
  change Sphere.velocity z (horizontal (Sphere.embed z)) = (1,0)
  apply Prod.ext <;> dsimp [Sphere.velocity,horizontal,Sphere.embed] <;>
    field_simp [(Sphere.size_pos z).ne'] <;> ring

theorem regular (z : Plane) : horizontal (liftPoint z) ≠ 0 := by
  have he := field_eq z
  intro hn
  rw [planeField,hn,map_zero] at he
  exact zero_ne_one (congrArg Prod.fst he : (0:ℝ) = 1)

open FirstOrder.Language

private def valueTerm (a : ℝ) : inputLanguage.Term (Fin 2) := .func (Operation.constant a) Fin.elim0

private lemma less (t u : inputLanguage.Term (Fin 2)) :
    (univ : Set ℝ).Definable inputLanguage {v | t.realize v < u.realize v} := by
  let R : inputLanguage.Relations 2 := Predicate.less
  apply Set.Definable.mono (B := univ) (A := ∅) _ (empty_subset _)
  refine empty_definable_iff.mpr ⟨R.formula₂ t u,?_⟩
  ext v
  simp only [mem_ofPred_eq,Formula.realize_rel₂]
  rfl

private lemma xeq (a : ℝ) : (univ : Set ℝ).Definable inputLanguage {v : Fin 2 → ℝ | v 0 = a} := by
  apply Set.Definable.mono (B := univ) (A := ∅) _ (empty_subset _)
  refine empty_definable_iff.mpr ⟨(Term.var 0).equal (valueTerm a),?_⟩
  ext v
  simp only [mem_ofPred_eq,Formula.realize_equal]
  rfl

theorem described : Described sides := by
  have hu : (univ : Set ℝ).Definable inputLanguage {v : Fin 2 → ℝ | v 1 ∈ unit} :=
    (less (valueTerm 0) (.var 1)).inter (less (.var 1) (valueTerm 1))
  let e := (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod
    (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ)
  refine ⟨2,e ⁻¹' sides,e,((xeq 0).inter hu).union ((xeq 1).inter hu),?_⟩
  ext z
  exact ⟨fun h => ⟨![z.1,z.2],h,rfl⟩,fun ⟨_,h,he⟩ => he ▸ h⟩

theorem adapted : Adapted horizontal sides {square} := by
  refine ⟨described,finite_singleton _,?_⟩
  rintro A hA
  rw [mem_singleton_iff.mp hA]
  refine ⟨Example.square_described,?_,Or.inl Example.square_homeo,.inl ?_,.inl ?_⟩
  · apply disjoint_left.mpr
    rintro p (⟨hx,_⟩ | ⟨hx,_⟩) h
    · exact h.1.1.ne' hx
    exact h.1.2.ne hx
  · intro z _
    change 0 ≤ (planeField horizontal z).1
    rw [field_eq]
    exact zero_le_one
  intro z _
  change 0 ≤ (planeField horizontal z).2
  rw [field_eq]

def line (u : ℝ) (t : ℝ) := liftPoint (t,changeCoord u)

theorem line_deriv (u t : ℝ) : HasDerivAt (line u) (horizontal (line u t)) t := by
  let z := (t,changeCoord u)
  have hp : HasDerivAt (fun t : ℝ => (t,changeCoord u))
      (Sphere.velocity z (horizontal (liftPoint z))) t := by
    rw [← Example.ordinary_velocity,field_eq]
    exact (hasDerivAt_id' t).prodMk (hasDerivAt_const t (changeCoord u))
  exact Sphere.embed_deriv hp (tangent _ (Sphere.embed_mem z))

theorem successor {u : ℝ} (hu : u ∈ unit) :
    next horizontal (gates sides false) (interiors {square}) (inlet u) (outlet (changeCoord u)) := by
  have hx : inlet u ∈ gates sides false :=
    mem_image_of_mem _ (show (0,changeCoord u) ∈ sides from .inl ⟨rfl,maps hu⟩)
  have hy : outlet (changeCoord u) ∈ gates sides false :=
    mem_image_of_mem _ (show (1,changeCoord u) ∈ sides from .inr ⟨rfl,maps hu⟩)
  have hn : inlet u ≠ outlet (changeCoord u) :=
    fun he => zero_ne_one (congrArg Prod.fst (lift_injective he) : (0:ℝ) = 1)
  refine ⟨hx,hy,hn,liftPoint '' square,⟨square,rfl,rfl⟩,Sphere.embed_mem _,Sphere.embed_mem _,
    regular _,regular _,some 0,some 1,line u,nonempty_Ioo.mpr zero_lt_one,?_,
    (line_deriv u 0).continuousAt.continuousWithinAt,
    (line_deriv u 1).continuousAt.continuousWithinAt⟩
  intro t ht
  exact ⟨line_deriv u t,regular _,mem_image_of_mem _ ⟨ht,maps hu⟩,Sphere.embed_mem _⟩

theorem correspondence : Correspondence changeCoord := by
  have ha := analytic 0 zero_lt_one
  refine ⟨horizontal,_,_,inlet,outlet,1,field_analytic,adapted.sections false,?_,?_,zero_lt_one,
    ?_,?_,eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ h => successor h⟩
  · exact Sphere.analytic_embed (analyticAt_const.prod ha)
  · exact Sphere.analytic_embed (analyticAt_const.prod analyticAt_id)
  · intro x _ y _ he
    exact congrArg Prod.snd (lift_injective he)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [at_zero] using ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ h => (maps h).1

theorem verified : Claims := by
  refine ⟨analytic,at_zero,increasing,onto_unit,field_analytic,field_eq,adapted,correspondence,
    ?_,obstruction⟩
  intro u hu v _
  constructor
  · intro hv
    have he : outlet (changeCoord u) = outlet v :=
      (forward_unique field_analytic (adapted.sections false) (inlet u)).unique
        (.inl (successor hu)) (.inl hv)
    exact congrArg Prod.snd (lift_injective he)
  rintro rfl
  exact successor hu

end Speissegger.LeafChart
