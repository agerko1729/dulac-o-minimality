import Mathlib.ModelTheory.Definability
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Sum

/-! Transfer definability along a change of signature whose primitive
functions and relations are definable with real parameters. -/
noncomputable section
open Set FirstOrder FirstOrder.Language
namespace Short.Interpret

variable {L M : FirstOrder.Language} [L.Structure ℝ] [M.Structure ℝ]
variable (hf : ∀ {n} (f : M.Functions n),
  (univ : Set ℝ).DefinableFun L (Structure.funMap f))
variable (hr : ∀ {n} (r : M.Relations n),
  (univ : Set ℝ).Definable L {x | Structure.RelMap r x})

include hf in
theorem term {α β : Type} (g : (β → ℝ) → α → ℝ)
    (hg : (univ : Set ℝ).DefinableMap L g) (t : M.Term α) :
    (univ : Set ℝ).DefinableFun L (fun v => t.realize (g v)) := by
  induction t with
  | var a => exact hg a
  | func f ts ih => exact (hf f).comp (fun i => ih i)

include hf hr in
theorem formula {α : Type} {n : ℕ} (φ : M.BoundedFormula α n) :
    ∀ {β : Type} [Finite β] (g : (β → ℝ) → α → ℝ) (w : (β → ℝ) → Fin n → ℝ),
      (univ : Set ℝ).DefinableMap L g → (univ : Set ℝ).DefinableMap L w →
      (univ : Set ℝ).Definable L {v | φ.Realize (g v) (w v)} := by
  induction φ with
  | @falsum n =>
    intro β _ g w hg hw
    exact Set.definable_empty
  | @equal n t u =>
    intro β _ g w hg hw
    let G := fun v => Sum.elim (g v) (w v)
    have hG : (univ : Set ℝ).DefinableMap L G := by
      rintro (i | i)
      · exact hg i
      · exact hw i
    exact (term hf _ hG t).ofPred_eq (term hf _ hG u)
  | @rel n k r ts =>
    intro β _ g w hg hw
    let G := fun v => Sum.elim (g v) (w v)
    have hG : (univ : Set ℝ).DefinableMap L G := by
      rintro (i | i)
      · exact hg i
      · exact hw i
    exact (hr r).preimage_map (fun i => term hf _ hG (ts i))
  | @imp n p q ihp ihq =>
    intro β _ g w hg hw
    convert (ihp g w hg hw).compl.union (ihq g w hg hw) using 1
    ext v
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, BoundedFormula.realize_imp]
    tauto
  | @all n p ih =>
    intro β _ g w hg hw
    let u := fun (v : β ⊕ Unit → ℝ) => v ∘ Sum.inl
    let a := fun v => g (u v)
    let b : (β ⊕ Unit → ℝ) → Fin (n+1) → ℝ := fun v => Fin.snoc (w (u v)) (v (.inr ()))
    have hu : (univ : Set ℝ).DefinableMap L u := fun _ => Set.DefinableFun.proj L
    have ha : (univ : Set ℝ).DefinableMap L a := fun i => (hg i).comp hu
    have hb : (univ : Set ℝ).DefinableMap L b := by
      intro i
      induction i using Fin.lastCases with
      | last => simp only [b, Fin.snoc_last]; exact Set.DefinableFun.proj L
      | cast i => simp only [b, Fin.snoc_castSucc]; exact (hw i).comp hu
    let _ := Fintype.ofFinite β
    have hc := (ih a b ha hb).forall_of_finite
    convert hc using 1
    ext v
    simp only [mem_ofPred_eq, BoundedFormula.realize_all]
    constructor
    · intro h t
      exact h (t ())
    · intro h t
      exact h (fun _ => t)

include hf hr in
theorem transfer {s : Set ℝ} (hs : (univ : Set ℝ).Definable₁ M s) :
    (univ : Set ℝ).Definable₁ L s := by
  change (univ : Set ℝ).Definable M {v : Fin 1 → ℝ | v 0 ∈ s} at hs
  change (univ : Set ℝ).Definable L {v : Fin 1 → ℝ | v 0 ∈ s}
  obtain ⟨φ,he⟩ := Set.definable_iff_exists_formula_sum.mp hs
  rw [he]
  apply formula hf hr φ
  · rintro (a | i)
    · exact L.definableFun_const _ (mem_univ _)
    · exact Set.DefinableFun.proj L
  · exact fun i => i.elim0

end Short.Interpret
