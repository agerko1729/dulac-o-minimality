import Short.Interpret
import Short.GraphDefinable

/-! Every formula using the total functions translates to a definable
relation in the language of their graphs. -/
noncomputable section
open Set FirstOrder.Language
namespace Short.Full

theorem fromGraph {T : ℝ → ℝ} (ht : TetrationOMinimal T) : OMinimal T := by
  let _ := graphModel T
  let _ := model T
  have hf : ∀ {n} (f : lang.Functions n),
      (univ : Set ℝ).DefinableFun language (Structure.funMap f) := by
    intro n f
    cases f with
    | real r => exact language.definableFun_const _ (mem_univ r)
    | add => exact (Set.DefinableFun.fun_symbol (L := language) .add).of_empty
    | mul => exact (Set.DefinableFun.fun_symbol (L := language) .mul).of_empty
    | exp => exact definable_exp T
    | tetration => exact definable_T T
    | analytic f h => exact definable_restriction T f h
    | neg =>
      have hm : (univ : Set ℝ).DefinableFun language
          (fun v : Fin 2 → ℝ => v 0 * v 1) :=
        (Set.DefinableFun.fun_symbol (L := language) .mul).of_empty
      have hp : (univ : Set ℝ).DefinableMap language
          (fun v : Fin 1 → ℝ => ![-1,v 0]) := by
        intro i
        fin_cases i
        · exact language.definableFun_const _ (mem_univ (-1 : ℝ))
        · exact Set.DefinableFun.proj language
      change (univ : Set ℝ).DefinableFun language (fun v : Fin 1 → ℝ => -v 0)
      simpa using hm.comp hp
  have hr : ∀ {n} (r : lang.Relations n),
      (univ : Set ℝ).Definable language {x | Structure.RelMap r x} := by
    intro n r
    cases r
    exact graphSymbol T .lt
  intro s hs
  exact ht s (Interpret.transfer hf hr hs)

end Short.Full
