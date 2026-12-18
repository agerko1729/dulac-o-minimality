module
public import FixedQuestion
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Fixed
open Question FamilyQuestion
set_option autoImplicit false

open FirstOrder.Language

private abbrev Tm := restrictedField.Term (Fin 3)

private theorem lt_term (u v : Tm) :
    (univ : Set ℝ).Definable restrictedField {z : Fin 3 → ℝ | u.realize z < v.realize z} := by
  let R : restrictedField.Relations 2 := FamilyQuestion.Relation.less
  apply Set.Definable.mono (B := univ) _ (empty_subset _)
  apply empty_definable_iff.mpr
  refine ⟨R.formula₂ u v,Set.ext fun z => ?_⟩
  rw [mem_ofPred_eq,mem_ofPred_eq,Formula.realize_rel₂]
  rfl

private theorem eq_term (u v : Tm) :
    (univ : Set ℝ).Definable restrictedField {z : Fin 3 → ℝ | u.realize z = v.realize z} := by
  apply Set.Definable.mono (B := univ) _ (empty_subset _)
  exact empty_definable_iff.mpr ⟨u.equal v,Set.ext fun z => Formula.realize_equal.symm⟩

private def coord : (Plane × ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  let p := ContinuousLinearMap.fst ℝ Plane ℝ
  ContinuousLinearMap.pi ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp p,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp p, ContinuousLinearMap.snd ℝ Plane ℝ]

private theorem restricted_term {a b : Plane} {f : Plane → ℝ}
    (ha : AnalyticOnNhd ℝ f (Icc a.1 b.1 ×ˢ Icc a.2 b.2)) :
    ∃ u : Tm, ∀ p ∈ Icc a.1 b.1 ×ˢ Icc a.2 b.2, ∀ t : ℝ, u.realize (coord (p,t)) = f p := by
  let A := ![a.1,a.2]
  let B := ![b.1,b.2]
  let v : (Fin 2 → ℝ) →L[ℝ] Plane := (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)
  have hf : AnalyticOnNhd ℝ (f ∘ v) (Icc A B) := by
    intro z hz
    exact (ha (v z) ⟨⟨hz.1 0,hz.2 0⟩,⟨hz.1 1,hz.2 1⟩⟩).comp (v.analyticAt z)
  let u : Tm := .func (.restricted A B (f ∘ v) hf) (fun i => .var i.castSucc)
  refine ⟨u,fun p hp t => ?_⟩
  let z := fun i : Fin 2 => coord (p,t) i.castSucc
  have hz : z ∈ Icc A B := by
    constructor
    · intro i
      fin_cases i
      · exact hp.1.1
      · exact hp.2.1
    · intro i
      fin_cases i
      · exact hp.1.2
      · exact hp.2.2
  change (Icc A B).indicator (f ∘ v) z = f p
  rw [indicator_of_mem hz]
  rfl

/-- Interior inequalities and the equation tP=Q encode the slope by
restricted analytic symbols even when the slope itself is unbounded. -/
theorem given_slope {a b : Plane} {V : Plane → Plane}
    (ha : AnalyticOnNhd ℝ V (Icc a.1 b.1 ×ˢ Icc a.2 b.2)) :
    Given restrictedField (graph (region a b V) (slope V)) := by
  obtain ⟨P,hP⟩ := restricted_term (f := fun p => (V p).1) fun p hp => analyticAt_fst.comp (ha p hp)
  obtain ⟨Q,hQ⟩ := restricted_term (f := fun p => (V p).2) fun p hp => analyticAt_snd.comp (ha p hp)
  let c := fun r : ℝ => (Term.func (.constant r) Fin.elim0 : Tm)
  let tP : Tm := .func .multiply ![.var 2,P]
  let S := {z : Fin 3 → ℝ |
    (((a.1 < z 0 ∧ z 0 < b.1) ∧ (a.2 < z 1 ∧ z 1 < b.2)) ∧ P.realize z ≠ 0) ∧
    Q.realize z = z 2 * P.realize z}
  have hS : (univ : Set ℝ).Definable restrictedField S :=
    ((((lt_term (c a.1) (.var 0)).inter (lt_term (.var 0) (c b.1))).inter
      ((lt_term (c a.2) (.var 1)).inter (lt_term (.var 1) (c b.2)))).inter
      (eq_term P (c 0)).compl).inter (eq_term Q tP)
  refine ⟨3,S,coord,hS,Set.ext fun ⟨p,t⟩ => ?_⟩
  let R := Ioo a.1 b.1 ×ˢ Ioo a.2 b.2
  change ((p ∈ R ∧ (V p).1 ≠ 0) ∧ (V p).2 / (V p).1 = t) ↔
    ((p ∈ R ∧ P.realize (coord (p,t)) ≠ 0) ∧ Q.realize (coord (p,t)) = t * P.realize (coord (p,t)))
  by_cases h : p ∈ R
  · have hk : p ∈ Icc a.1 b.1 ×ˢ Icc a.2 b.2 := ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
    rw [hP p hk,hQ p hk]
    exact and_congr_right fun hs => div_eq_iff hs.2
  · simp [h]

end Speissegger.Fixed
