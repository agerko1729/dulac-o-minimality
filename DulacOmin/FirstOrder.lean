module

public import DulacOmin.FamiliesDefinable
public import DulacOmin.Interpretation
public import Mathlib.ModelTheory.Definability

@[expose] public section

/-!
# From geometric definability to first-order languages

A language may name any number of definable functions and relations.
Parameters may range over the whole real line. This translation uses
Mathlib's semantics, including quantified formulas.
-/

noncomputable section
open Set FirstOrder.Language FirstOrder.Language.Structure Hilbert16.Interior.Bridge

namespace DulacOmin

variable {T : Set Atom} {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem DefMap.tuple {n : ℕ} {f : X → Fin n → ℝ}
    (hf : ∀ i, DefMap T univ (fun x => f x i)) : DefMap T univ f := by
  let L (i : Fin n) : X × (Fin n → ℝ) →L[ℝ] X × ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))
  have he : graphOn univ f = ⋂ i, L i ⁻¹' graphOn univ (fun x => f x i) := by
    ext z
    simp only [mem_iInter, mem_preimage, graphOn, mem_ofPred_eq, mem_univ, true_and]
    exact funext_iff
  rw [DefMap,he]
  exact Definable.finite_iInter fun i => (hf i).graph.pull (L i)

structure Interprets (T : Set Atom) (L : FirstOrder.Language) [L.Structure ℝ] : Prop where
  functions : ∀ {n} (f : L.Functions n), DefMap T univ (funMap f : (Fin n → ℝ) → ℝ)
  relations : ∀ {n} (r : L.Relations n), Definable T {x : Fin n → ℝ | RelMap r x}

namespace Interprets

variable {L : FirstOrder.Language} [L.Structure ℝ] {α : Type}

theorem term (h : Interprets T L) (t : L.Term α) {v : X → α → ℝ}
    (hv : ∀ i, DefMap T univ (fun x => v x i)) :
    DefMap T univ (fun x => t.realize (v x)) := by
  induction t with
  | var i => exact hv i
  | func f ts ih => exact (DefMap.tuple ih).map (h.functions f)

theorem bounded (h : Interprets T L) {n : ℕ} (φ : L.BoundedFormula α n)
    (v : X → α → ℝ) (xs : X → Fin n → ℝ)
    (hv : ∀ i, DefMap T univ (fun x => v x i))
    (hs : ∀ i, DefMap T univ (fun x => xs x i)) :
    Definable T {x | φ.Realize (v x) (xs x)} := by
  induction φ generalizing X with
  | falsum => exact Definable.empty
  | equal t u =>
    have hk (i) : DefMap T univ (fun x => Sum.elim (v x) (xs x) i) := by
      cases i with
      | inl i => exact hv i
      | inr i => exact hs i
    have hd := ((h.term t hk).sub (h.term u hk)).test Definable.origin
    simpa only [BoundedFormula.Realize, mem_singleton_iff, sub_eq_zero] using hd
  | rel r ts =>
    have hk (i) : DefMap T univ (fun x => Sum.elim (v x) (xs x) i) := by
      cases i with
      | inl i => exact hv i
      | inr i => exact hs i
    exact (DefMap.tuple (fun i => h.term (ts i) hk)).test (h.relations r)
  | imp _ _ ia ib => exact (ia v xs hv hs).imp (ib v xs hv hs)
  | all _ ih =>
    let k := DefMap.var (T := T) (X := X × ℝ)
    have hsnoc (i) : DefMap T univ (fun z : X × ℝ => Fin.snoc (α := fun _ => ℝ) (xs z.1) z.2 i) := by
      induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last, id_eq] using k.snd
      | cast i => simpa only [Fin.snoc_castSucc, id_eq] using k.fst.map (hs i)
    exact (ih (fun z : X × ℝ => v z.1) (fun z => Fin.snoc (α := fun _ => ℝ) (xs z.1) z.2)
      (fun i => k.fst.map (hv i)) hsnoc).every

theorem definable (h : Interprets T L) {A : Set ℝ} {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : A.Definable L s) : Definable T s := by
  obtain ⟨φ,rfl⟩ := Set.definable_iff_exists_formula_sum.mp hs
  simp only [Formula.Realize]
  apply h.bounded
  · rintro (a | i)
    · exact DefMap.const (a : ℝ)
    · exact DefMap.linear (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)
  · exact fun i => Fin.elim0 i

/-- O-minimality for first-order definable unary sets, with parameters. -/
theorem unary (h : Interprets T L) (hm : OMinimal T) {A s : Set ℝ}
    (hs : A.Definable₁ L s) : Wilkie.UnaryPieceDecomposable s := by
  let K : ℝ →L[ℝ] Fin 1 → ℝ := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  exact hm s ((h.definable hs).pull K)

end Interprets
end DulacOmin
