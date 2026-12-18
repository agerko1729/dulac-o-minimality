import Short.FullStatement

/-!
The graph relations in the language give definable total functions.
We extend restricted functions by zero outside their natural domains.
-/

noncomputable section
open Set Function FirstOrder.Language
namespace Short.Full
set_option autoImplicit false

variable (T : ℝ → ℝ)

abbrev graphModel : language.Structure ℝ :=
  graphStructure (fun t x => -2 < t ∧ T t = x)

theorem graphSymbol {n : ℕ} (r : language.Relations n) :
    letI := graphModel T
    (univ : Set ℝ).Definable language
      {v : Fin n → ℝ | Structure.RelMap r v} := by
  let _ := graphModel T
  apply Set.Definable.mono (hAB := empty_subset _)
  rw [Set.empty_definable_iff]
  exact ⟨r.formula .var, rfl⟩

private theorem extendGraph {n : ℕ} (s : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) [DecidablePred (· ∈ s)]
    (hg : letI := graphModel T
          (univ : Set ℝ).Definable language
            {v : Option (Fin n) → ℝ | v ∘ some ∈ s ∧ v none = f (v ∘ some)}) :
    letI := graphModel T
    (univ : Set ℝ).DefinableFun language (fun v ↦ if v ∈ s then f v else 0) := by
  let _ := graphModel T
  have hs : (univ : Set ℝ).Definable language s := by
    convert hg.image_comp (some : Fin n → Option (Fin n)) using 1
    ext v
    constructor
    · intro hv
      exact ⟨fun i ↦ i.elim (f v) v, ⟨hv, rfl⟩, rfl⟩
    · rintro ⟨w,⟨hw,_⟩,rfl⟩
      exact hw
  have hz := language.definableFun_const (Fin n) (mem_univ (0 : ℝ))
  change (univ : Set ℝ).Definable language _
  convert hg.union ((hs.compl.preimage_comp some).inter hz) using 1
  ext v
  by_cases hv : v ∘ some ∈ s <;> simp [tupleGraph, hv, eq_comm]

theorem definable_exp :
    letI := graphModel T
    (univ : Set ℝ).DefinableFun language (fun x : Fin 1 → ℝ ↦ Real.exp (x 0)) := by
  let _ := graphModel T
  change (univ : Set ℝ).Definable language _
  convert (graphSymbol T .exp).preimage_comp ![some (0 : Fin 1), none] using 1
  ext v
  exact eq_comm

theorem definable_restriction {n : ℕ} (h : (Fin n → ℝ) → ℝ)
    (hh : AnalyticOnNhd ℝ h (Icc (-1) 1)) :
    letI := graphModel T
    (univ : Set ℝ).DefinableFun language ((Icc (-1) 1).indicator h) := by
  classical
  let _ := graphModel T
  have hext : (Icc (-1) 1).indicator h =
      fun v ↦ if v ∈ Icc (-1) 1 then h v else 0 := by
    funext v
    by_cases hv : v ∈ Icc (-1) 1 <;> simp [hv]
  rw [hext]
  apply extendGraph T (Icc (-1) 1) h
  convert (graphSymbol T (.analytic h hh)).preimage_comp
    (Fin.cons (none : Option (Fin n)) some) using 1
  ext v
  have he : Fin.tail (v ∘ Fin.cons none some) = v ∘ some := by
    funext i
    simp [Fin.tail]
  change _ ↔ Fin.tail (v ∘ Fin.cons none some) ∈ Icc (-1) 1 ∧
    (v ∘ Fin.cons none some) 0 = h (Fin.tail (v ∘ Fin.cons none some))
  simp [he]

theorem definable_T :
    letI := graphModel T
    (univ : Set ℝ).DefinableFun language
      (fun v : Fin 1 → ℝ => if -2 < v 0 then T (v 0) else 0) := by
  let _ := graphModel T
  apply extendGraph T {x : Fin 1 → ℝ | -2 < x 0} (fun x ↦ T (x 0))
  convert (graphSymbol T .inverse).preimage_comp ![some (0 : Fin 1), none] using 1
  ext v
  exact and_congr_right fun _ => eq_comm

end Short.Full
