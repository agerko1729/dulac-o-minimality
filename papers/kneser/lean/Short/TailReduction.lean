import Short.TailCoordinate
import Short.Interpret

/-! In the inverse-graph structure for the normalized Abel coordinate
the graph of the original tail is a polynomial preimage. -/
noncomputable section
open FirstOrder.Language Set
namespace Short.Tail

variable {B : ℝ → ℝ}

private theorem symbol {n : ℕ} (r : language.Relations n) :
    letI := graphStructure (fun t x => B x = t)
    (univ : Set ℝ).Definable language {x : Fin n → ℝ | Structure.RelMap r x} := by
  let _ := graphStructure (fun t x => B x = t)
  apply Set.Definable.mono (hAB := empty_subset _)
  rw [Set.empty_definable_iff]
  exact ⟨r.formula .var,rfl⟩

private theorem poly_map (b c : ℝ) :
    letI := graphStructure (fun t x => B x = t)
    (univ : Set ℝ).DefinableMap language (fun v : Fin 2 → ℝ =>
      ![v 1 + (-c), b + v 0 * v 0]) := by
  let _ := graphStructure (fun t x => B x = t)
  have hadd : (univ : Set ℝ).DefinableFun language (fun v : Fin 2 → ℝ => v 0 + v 1) :=
    (Set.DefinableFun.fun_symbol (L := language) .add).of_empty
  have hmul : (univ : Set ℝ).DefinableFun language (fun v : Fin 2 → ℝ => v 0 * v 1) :=
    (Set.DefinableFun.fun_symbol (L := language) .mul).of_empty
  have pair (f g : (Fin 2 → ℝ) → ℝ) (hf : (univ : Set ℝ).DefinableFun language f)
      (hg : (univ : Set ℝ).DefinableFun language g) :
      (univ : Set ℝ).DefinableMap language (fun v => ![f v,g v]) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  have hp (i : Fin 2) : (univ : Set ℝ).DefinableFun language (fun v : Fin 2 → ℝ => v i) :=
    Set.DefinableFun.proj language
  have hc (x : ℝ) : (univ : Set ℝ).DefinableFun language (fun _ : Fin 2 → ℝ => x) :=
    language.definableFun_const _ (mem_univ x)
  exact pair _ _ (hadd.comp (pair _ _ (hp 1) (hc (-c))))
    (hadd.comp (pair _ _ (hc b) (hmul.comp (pair _ _ (hp 0) (hp 0)))))

theorem reduction (ht : AbelTheorem) : TailTheorem := by
  intro A a ha hd he b hb
  obtain ⟨B,c,hB,hp,hn,he',hage⟩ := coordinate ha hd he
  have ho := ht B hB hp hn he'
  let M := graphStructure (fun u v => A (b + u^2) = v)
  let inst := graphStructure (fun t x => B x = t)
  have hf : ∀ {n} (f : language.Functions n),
      (univ : Set ℝ).DefinableFun language (@Structure.funMap language ℝ M n f) := by
    intro n f
    exact (Set.DefinableFun.fun_symbol (L := language) f).of_empty
  have hr : ∀ {n} (r : language.Relations n),
      (univ : Set ℝ).Definable language {v | @Structure.RelMap language ℝ M n r v} := by
    intro n r
    cases r with
    | lt => exact symbol (B:=B) .lt
    | exp => exact symbol (B:=B) .exp
    | analytic h hh => exact symbol (B:=B) (.analytic h hh)
    | inverse =>
      convert (symbol (B:=B) .inverse).preimage_map (poly_map (B:=B) b c) using 1
      ext v
      change A (b+(v 0)^2) = v 1 ↔ B (b + v 0 * v 0) = v 1 + (-c)
      rw [hage _ (by linarith [sq_nonneg (v 0)]),pow_two,← sub_eq_add_neg,eq_sub_iff_add_eq]
  intro s hs
  exact ho s (@Interpret.transfer language language inst M hf hr s hs)

end Short.Tail
