import Short.Full

/-! O-minimality of the reduct to the analytic-exponential language
(with the extra relation interpreted as empty). -/
noncomputable section
open FirstOrder.Language Set
namespace Short

theorem reduct {T : ℝ → ℝ} (ht : TetrationOMinimal T) :
    GraphOMinimal (fun _ _ => False) := by
  let M := graphStructure (fun _ _ => False)
  let inst := Full.graphModel T
  have hf : ∀ {n} (f : language.Functions n),
      (univ : Set ℝ).DefinableFun language (@Structure.funMap language ℝ M n f) := by
    intro n f
    exact (Set.DefinableFun.fun_symbol (L := language) f).of_empty
  have hr : ∀ {n} (r : language.Relations n),
      (univ : Set ℝ).Definable language {v | @Structure.RelMap language ℝ M n r v} := by
    intro n r
    cases r with
    | lt => exact Full.graphSymbol T .lt
    | exp => exact Full.graphSymbol T .exp
    | inverse => exact Set.definable_empty
    | analytic h hh => exact Full.graphSymbol T (.analytic h hh)
  intro s hs
  exact ht s (@Interpret.transfer language language inst M hf hr s hs)

end Short
