import Short.GraphStatement
import Short.TetrationGrowth
import Mathlib.Analysis.Analytic.Constructions

/-! A total, everywhere real-analytic, parameter-free definable function
in the expansion by the partial tetration graph. -/

noncomputable section
open FirstOrder.Language

namespace Short

def squareTetration (T : ℝ → ℝ) (t : ℝ) := T (t*t)

theorem squareTetration_definable (T : ℝ → ℝ) :
    letI := graphStructure (fun t x => -2 < t ∧ T t = x)
    (∅ : Set ℝ).DefinableFun language (fun x : Fin 1 → ℝ => squareTetration T (x 0)) := by
  let _ := graphStructure (fun t x => -2 < t ∧ T t = x)
  rw [Set.empty_definableFun_iff]
  let sq : language.Term (Option (Fin 1)) :=
    .func (show language.Functions 2 from .mul) (fun _ => .var (some 0))
  let r : language.Relations 2 := .inverse
  refine ⟨r.formula ![sq, .var none], ?_⟩
  ext v
  change T (v (some 0) * v (some 0)) = v none ↔ (r.formula ![sq, .var none]).Realize v
  rw [Formula.realize_rel]
  change T (v (some 0) * v (some 0)) = v none ↔
    -2 < v (some 0) * v (some 0) ∧ T (v (some 0) * v (some 0)) = v none
  have h : -2 < v (some 0) * v (some 0) := by nlinarith [sq_nonneg (v (some 0))]
  exact ⟨fun hv => ⟨h, hv⟩, fun hv => hv.2⟩

theorem squareTetration_analytic {T : ℝ → ℝ} (ha : ∀ t, -2 < t → AnalyticAt ℝ T t)
    (t : ℝ) : AnalyticAt ℝ (squareTetration T) t := by
  have hh : AnalyticAt ℝ (fun x : ℝ => x*x) t := analyticAt_id.mul analyticAt_id
  exact AnalyticAt.comp (f := fun x : ℝ => x*x) (ha (t*t) (by nlinarith [sq_nonneg t])) hh

theorem squareTetration_growth {T : ℝ → ℝ}
    (he : ∀ t, -2 < t → T (t+1) = Real.exp (T t))
    (n : ℕ) {t : ℝ} (ht : 5 * (n : ℝ) + 1 ≤ t) :
    Real.exp^[n] t < squareTetration T t := by
  have h : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hle : t ≤ t*t := by nlinarith
  exact ((Real.exp_strictMono.iterate n).monotone hle).trans_lt
    (tetration_growth he n (ht.trans hle))

/-- A transexponential expansion with a total real-analytic witness. -/
theorem analytic_witness (hex : TransexponentialTheorem) :
    ∃ (G : ℝ → ℝ → Prop) (F : ℝ → ℝ), GraphOMinimal G ∧
      (letI := graphStructure G
       (∅ : Set ℝ).DefinableFun language (fun x : Fin 1 → ℝ => F (x 0))) ∧
      (∀ t, AnalyticAt ℝ F t) ∧
      (∀ n : ℕ, ∀ t : ℝ, 5 * (n : ℝ) + 1 ≤ t → Real.exp^[n] t < F t) := by
  obtain ⟨T, _, he, ha, _, _, hom⟩ := hex
  exact ⟨_, squareTetration T, hom, squareTetration_definable T,
    squareTetration_analytic (fun t ht => (ha t ht).1), fun n _ ht =>
    squareTetration_growth he n ht⟩

end Short
