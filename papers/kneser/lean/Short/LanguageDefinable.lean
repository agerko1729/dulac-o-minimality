import Short.LanguageStatement

/-!
The graph relations in the language give definable total functions.
We extend restricted functions by zero outside their natural domains.
-/

noncomputable section
open Set Function FirstOrder.Language
namespace Short
set_option autoImplicit false

variable (A : ℝ → ℝ)

private theorem graphSymbol {n : ℕ} (r : language.Relations n) :
    letI := structureOf A
    (univ : Set ℝ).Definable language
      {v : Fin n → ℝ | Structure.RelMap r v} := by
  let _ := structureOf A
  apply Set.Definable.mono (hAB := empty_subset _)
  rw [Set.empty_definable_iff]
  exact ⟨r.formula .var, rfl⟩

private theorem extendGraph {n : ℕ} (s : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) [DecidablePred (· ∈ s)]
    (hg : letI := structureOf A
          (univ : Set ℝ).Definable language
            {v : Option (Fin n) → ℝ | v ∘ some ∈ s ∧ v none = f (v ∘ some)}) :
    letI := structureOf A
    (univ : Set ℝ).DefinableFun language (fun v ↦ if v ∈ s then f v else 0) := by
  let _ := structureOf A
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
    letI := structureOf A
    (univ : Set ℝ).DefinableFun language (fun x : Fin 1 → ℝ ↦ Real.exp (x 0)) := by
  let _ := structureOf A
  change (univ : Set ℝ).Definable language _
  convert (graphSymbol A .exp).preimage_comp ![some (0 : Fin 1), none] using 1
  ext v
  exact eq_comm

theorem definable_abel :
    letI := structureOf A
    (univ : Set ℝ).DefinableFun language (fun x : Fin 1 → ℝ ↦ A (x 0)) := by
  let _ := structureOf A
  exact (graphSymbol A .inverse).preimage_comp ![none, some (0 : Fin 1)]

theorem definable_restriction {n : ℕ} (h : (Fin n → ℝ) → ℝ)
    (hh : AnalyticOnNhd ℝ h (Icc (-1) 1)) :
    letI := structureOf A
    (univ : Set ℝ).DefinableFun language ((Icc (-1) 1).indicator h) := by
  classical
  let _ := structureOf A
  have hext : (Icc (-1) 1).indicator h =
      fun v ↦ if v ∈ Icc (-1) 1 then h v else 0 := by
    funext v
    by_cases hv : v ∈ Icc (-1) 1 <;> simp [hv]
  rw [hext]
  apply extendGraph A (Icc (-1) 1) h
  convert (graphSymbol A (.analytic h hh)).preimage_comp
    (Fin.cons (none : Option (Fin n)) some) using 1
  ext v
  have he : Fin.tail (v ∘ Fin.cons none some) = v ∘ some := by
    funext i
    simp [Fin.tail]
  change _ ↔ Fin.tail (v ∘ Fin.cons none some) ∈ Icc (-1) 1 ∧
    (v ∘ Fin.cons none some) 0 = h (Fin.tail (v ∘ Fin.cons none some))
  simp [he]

/-- For an injective Abel coordinate with range `(b,∞)`, the inverse
completed by zero for arguments up to `b` is definable. -/
theorem definable_inverse (hinj : Injective A) {b : ℝ} (hr : range A = Ioi b) :
    letI := structureOf A
    (univ : Set ℝ).DefinableFun language
      (fun x : Fin 1 → ℝ ↦ if b < x 0 then invFun A (x 0) else 0) := by
  let _ := structureOf A
  apply extendGraph A {x : Fin 1 → ℝ | b < x 0} (fun x ↦ invFun A (x 0))
  convert (graphSymbol A .inverse).preimage_comp ![some (0 : Fin 1), none] using 1
  ext v
  change (b < v (some 0) ∧ v none = invFun A (v (some 0))) ↔ A (v none) = v (some 0)
  constructor
  · rintro ⟨hl,he⟩
    rw [he]
    exact invFun_eq (show v (some 0) ∈ range A by rwa [hr])
  · intro he
    rw [← he]
    exact ⟨show A (v none) ∈ Ioi b by rw [← hr]; exact mem_range_self _,
      (leftInverse_invFun hinj _).symm⟩

end Short
