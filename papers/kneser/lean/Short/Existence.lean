import Short.Results
import Short.Seed
import Short.RealAbelInverse
import Short.AnalyticWitness

/-! Existence independent of Kneser's conformal mapping construction. -/
noncomputable section
namespace Short

theorem transexponential : TransexponentialTheorem :=
  transexponential_of_abel analytic_abel_oMinimal exists_analytic_abel

theorem Full.transexponential : Full.TransexponentialTheorem := by
  obtain ⟨T,hn,he,hh,hz,_,hT⟩ := Short.transexponential
  exact ⟨T, hn, he, hh, hz, fun n _ ht => tetration_growth he n ht, hT, Full.fromGraph hT⟩

theorem definable_analytic_transexponential :
    ∃ (G : ℝ → ℝ → Prop) (F : ℝ → ℝ), GraphOMinimal G ∧
      (letI := graphStructure G
       (∅ : Set ℝ).DefinableFun language (fun x : Fin 1 → ℝ => F (x 0))) ∧
      (∀ t, AnalyticAt ℝ F t) ∧
      (∀ n : ℕ, ∀ t : ℝ, 5 * (n : ℝ) + 1 ≤ t → Real.exp^[n] t < F t) :=
  analytic_witness transexponential

end Short
