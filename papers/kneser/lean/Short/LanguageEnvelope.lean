import Short.LanguageStatement
import Short.LanguageGraphs
import AbelFormalization.ProjectedZeroComplementCriterion

/-!
The proof for the Boolean and quantifier steps and the conversion from
a component bound to interval pieces are adapted from Artem Chernikov's
`ProjectedZeroComplementCriterion`, acf1a5a (Apache-2.0). The atomic
semantics here use an arbitrary number of analytic arguments.
-/

noncomputable section
open AbelFormalization Set Function FirstOrder FirstOrder.Language
namespace Short
set_option autoImplicit false

def term (A : ℝ → ℝ) {n l : ℕ}
    (t : language[[(Set.univ : Set ℝ)]].Term (Fin n ⊕ Fin l)) :
    RealEuclideanFunction (n+l) := by
  let _ : language.Structure ℝ := structureOf A
  exact fun v ↦ t.realize (Sum.elim (realEuclideanTakeLeft v) (realEuclideanTakeRight v))

theorem term_mem (A : ℝ → ℝ) {n l : ℕ}
    (t : language[[(Set.univ : Set ℝ)]].Term (Fin n ⊕ Fin l)) :
    AnalyticForm A (n+l) (term A t) := by
  let _ : language.Structure ℝ := structureOf A
  induction t with
  | var i =>
      cases i with
      | inl i => exact AnalyticForm.coord (Fin.castAdd l i)
      | inr i => exact AnalyticForm.coord (Fin.natAdd n i)
  | @func k f ts ih =>
      cases f with
      | inl f =>
          cases f with
          | add => exact (ih 0).add (ih 1)
          | mul => exact (ih 0).mul (ih 1)
      | inr f =>
          cases k with
          | zero => exact AnalyticForm.const (f : ℝ)
          | succ _ => nomatch f

def realization (A : ℝ → ℝ) {n l : ℕ}
    (φ : language[[(Set.univ : Set ℝ)]].BoundedFormula (Fin n) l) :
    Set (RealEuclidean (n+l)) := by
  let _ : language.Structure ℝ := structureOf A
  exact {v | φ.Realize (realEuclideanTakeLeft v) (realEuclideanTakeRight v)}

variable {A : ℝ → ℝ} (hinj : Injective A) (heq : ∀ x, A (Real.exp x) = A x + 1)
include hinj heq

theorem relation_mem {n l k : ℕ} (R : language[[(Set.univ : Set ℝ)]].Relations k)
    (ts : Fin k → language[[(Set.univ : Set ℝ)]].Term (Fin n ⊕ Fin l)) :
    IsProjectedZeroSet (analyticFamily A) (realization A (.rel R ts)) := by
  let _ : language.Structure ℝ := structureOf A
  cases R with
  | inl R =>
      cases R with
      | lt => exact Pz.lt (term_mem A (ts 0)) (term_mem A (ts 1))
      | exp => exact Pz.exp hinj heq (term_mem A (ts 0)) (term_mem A (ts 1))
      | inverse => exact Pz.inverse hinj heq (term_mem A (ts 0)) (term_mem A (ts 1))
      | @analytic d h hh =>
          exact Pz.box h hh (x := fun v i ↦ term A (ts i.succ) v)
            (fun i ↦ term_mem A (ts i.succ)) (term_mem A (ts 0))
  | inr R => nomatch R

theorem realization_mem (env : ProjectedZeroComplementEnvelope (analyticFamily A)) {n l : ℕ}
    (φ : language[[(Set.univ : Set ℝ)]].BoundedFormula (Fin n) l) :
    realization A φ ∈ env.sets (n+l) := by
  let _ : language.Structure ℝ := structureOf A
  induction φ with
  | @falsum l =>
      simpa [realization, BoundedFormula.Realize] using env.empty_mem (n+l)
  | @equal l t u =>
      exact env.projectedZero_mem (Pz.eqn (term_mem A t) (term_mem A u))
  | @rel l k R ts =>
      exact env.projectedZero_mem (relation_mem hinj heq R ts)
  | @imp l φ ψ hφ hψ =>
      convert env.union_mem (env.compl_mem hφ) hψ using 1
      ext v
      simp only [realization, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq,
        BoundedFormula.realize_imp]
      tauto
  | @all l φ ih =>
      convert env.universalBoundProjection_mem ih using 1
      ext v
      simp only [realization, realEuclideanUniversalBoundProjection, Set.mem_ofPred_eq,
        BoundedFormula.realize_all]
      constructor
      · intro h b
        simpa using h b
      · intro h b
        simpa using h b

theorem oMinimal_of_envelope (env : ProjectedZeroComplementEnvelope (analyticFamily A)) :
    Short.OMinimal A := by
  intro s hs
  let _ : language.Structure ℝ := structureOf A
  change (Set.univ : Set ℝ).Definable language {v : Fin 1 → ℝ | v 0 ∈ s} at hs
  rcases hs with ⟨φ, hφ⟩
  have hmem := realization_mem hinj heq env φ
  have hset : realization A φ = {v : RealEuclidean 1 | v 0 ∈ s} := by
    rw [hφ]
    ext v
    simp only [Set.mem_ofPred_eq, realization]
    have hleft : realEuclideanTakeLeft (n := 1) (m := 0) v = v := by
      funext i
      simp [realEuclideanTakeLeft]
    rw [hleft]
    simp only [FirstOrder.Language.Formula.Realize]
    rw [show (@default (Fin 0 → ℝ) Unique.instInhabited) =
        realEuclideanTakeRight (n := 1) (m := 0) v from Subsingleton.elim _ _]
  rw [hset] at hmem
  obtain ⟨N, hN⟩ := env.unary_component_bound hmem
  let X := {v : RealEuclidean 1 | v 0 ∈ s}
  have cardBound : ENat.card (ConnectedComponents (realEuclideanOneCoordinateImage X)) ≤ N :=
    (enatCard_connectedComponents_le_of_continuous_surjective
      (continuous_realEuclideanOneToCoordinateImage X)
      (surjective_realEuclideanOneToCoordinateImage X)).trans hN
  have himg : realEuclideanOneCoordinateImage X = s := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hx
      exact ⟨fun _ ↦ x, hx, rfl⟩
  rw [himg] at cardBound
  obtain ⟨q, pieces, hp⟩ := unaryPieceDecomposable_of_enatCard_connectedComponents_le s N cardBound
  refine ⟨q, fun i ↦ (pieces i).carrier, hp, ?_⟩
  intro i
  dsimp only
  cases pieces i with
  | point x => exact .inl ⟨x, rfl⟩
  | bounded x y => exact .inr (.inl ⟨x, y, rfl⟩)
  | leftRay y => exact .inr (.inr (.inl ⟨y, rfl⟩))
  | rightRay x => exact .inr (.inr (.inr (.inl ⟨x, rfl⟩)))
  | whole => exact .inr (.inr (.inr (.inr rfl)))

end Short
