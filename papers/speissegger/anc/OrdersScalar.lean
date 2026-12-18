module
public import OrdersQuestion
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Linear substitutions in Cartesian coordinates -/

@[expose] public section
noncomputable section
open Set FirstOrder.Language
namespace Speissegger.Orders
set_option autoImplicit false

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ]

theorem field_of_symbols (p q : L.Functions 2) (r : L.Relations 2)
    (hp : ∀ v : Fin 2 → ℝ, Structure.funMap p v = v 0 + v 1)
    (hq : ∀ v : Fin 2 → ℝ, Structure.funMap q v = v 0 * v 1)
    (hr : ∀ v : Fin 2 → ℝ, Structure.RelMap r v ↔ v 0 < v 1) : Field L := by
  constructor
  · rw [← funext hp]
    exact DefinableFun.of_empty (DefinableFun.fun_symbol p)
  · rw [← funext hq]
    exact DefinableFun.of_empty (DefinableFun.fun_symbol q)
  · apply Set.Definable.mono (B := univ) _ (empty_subset _)
    refine empty_definable_iff.mpr ⟨r.formula₂ (Term.var 0) (Term.var 1),Set.ext fun v => ?_⟩
    rw [mem_ofPred_eq,mem_ofPred_eq,mem_ofPred_eq,Formula.realize_rel₂,hr]
    rfl

instance (P : Question.Predicates) : Field (fieldLanguage P) :=
  field_of_symbols Op.add Op.mul Question.Predicate.less
    (fun _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl)

instance (U : Set (ℝ → ℝ)) (P : Question.Predicates) : Field (Question.language U P) :=
  field_of_symbols Question.Operation.add Question.Operation.multiply Question.Predicate.less
    (fun _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl)

variable {ι κ : Type} {f g : (ι → ℝ) → ℝ}

theorem column (hf : (univ : Set ℝ).DefinableFun L f) (hg : (univ : Set ℝ).DefinableFun L g) :
    (univ : Set ℝ).DefinableMap L (fun v => ![f v,g v]) := by
  intro i
  fin_cases i
  · exact hf
  · exact hg

variable [Field L]

theorem plus (hf : (univ : Set ℝ).DefinableFun L f) (hg : (univ : Set ℝ).DefinableFun L g) :
    (univ : Set ℝ).DefinableFun L (fun v => f v + g v) :=
  DefinableFun.comp (column hf hg) Field.add

theorem times (hf : (univ : Set ℝ).DefinableFun L f) (hg : (univ : Set ℝ).DefinableFun L g) :
    (univ : Set ℝ).DefinableFun L (fun v => f v * g v) :=
  DefinableFun.comp (column hf hg) Field.mul

theorem linearScalar [Fintype ι] (e : (ι → ℝ) →ₗ[ℝ] ℝ) :
    (univ : Set ℝ).DefinableFun L e := by
  classical
  let b (i : ι) : ι → ℝ := Pi.single i 1
  have he (v : ι → ℝ) : e v = ∑ i, v i * e (b i) := by
    have h : ∑ i, v i • b i = v := by
      ext j
      simp [b,Pi.single_apply,Finset.sum_apply,mul_ite]
    exact (congrArg e h.symm).trans (by simp)
  have hs (s : Finset ι) : (univ : Set ℝ).DefinableFun L (fun v => ∑ i ∈ s, v i * e (b i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using L.definableFun_const ι (mem_univ (0:ℝ))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact plus (times (DefinableFun.proj L) (L.definableFun_const ι (mem_univ _))) ih
  rw [show (⇑e : (ι → ℝ) → ℝ) = _ from funext he]
  exact hs Finset.univ

theorem linearTuple [Fintype ι] (e : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) :
    (univ : Set ℝ).DefinableMap L e := fun i => linearScalar ((LinearMap.proj i).comp e)

end Speissegger.Orders
