module

public import SharpLN.RefinedBoxes
public import SharpLN.ReindexChains
public import SharpLN.VariableFrame
import Mathlib.Logic.Equiv.Sum

/-!
# Separating logarithmic from ordinary parameters

Convert the coordinates of a refined product to the index
sets used for pivot charts. Variables on ordinary axes do
not enter the log walls.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Refinement

noncomputable section

open Walls

variable {ι : Type*} [Fintype ι] (e : ι → Axis)

def disc (i : ι) : Prop := (e i).isSome = false

instance : DecidablePred (disc e) := fun i => inferInstanceAs (Decidable ((e i).isSome = false))

abbrev ordinary := Fintype.card {i // disc e i}
abbrev logs := Fintype.card {i // ¬disc e i}

def numbering : Step.Prior (ordinary e) (logs e) ≃ ι :=
  ((Fintype.equivFin {i // disc e i}).symm.sumCongr (Fintype.equivFin {i // ¬disc e i}).symm).trans
    (Equiv.sumCompl (disc e))

theorem dimension : ordinary e + logs e = Fintype.card ι := by
  simpa using Fintype.card_congr (numbering e)

theorem left (i : Fin (ordinary e)) : e (numbering e (.inl i)) = none := by
  have h : disc e (numbering e (.inl i)) := ((Fintype.equivFin {i // disc e i}).symm i).property
  cases he : e (numbering e (.inl i)) <;> simp_all [disc]

def edges : Edges (logs e) := fun j => (e (numbering e (.inr j))).getD .ray

theorem right (i : Fin (logs e)) : e (numbering e (.inr i)) = some (edges e i) := by
  have h : ¬disc e (numbering e (.inr i)) := ((Fintype.equivFin {i // ¬disc e i}).symm i).property
  cases he : e (numbering e (.inr i)) <;> simp_all [disc, edges]

def relabel : Relabel (Step.source (ordinary e) (edges e)) (product e) where
  index := numbering e
  euler i := by
    cases i with
    | inl i => simp [Step.source, left]
    | inr i => simp [Step.source, right, logarithmic]
  inner i _ := by
    cases i with
    | inl i => simp [product, inner, left, Step.source, Mixed.product]
    | inr i => simp [product, inner, right, Step.source, Mixed.product, logarithmic]

def wall (c : ι → ℤ) (b : ℝ) : Wall (logs e) := ⟨b, fun i => c (numbering e (.inr i))⟩

theorem wall_eval {c : ι → ℤ} (hc : ∀ i ∉ (product e).euler, c i = 0) (b : ℝ)
    (x : Step.Prior (ordinary e) (logs e) → ℂ) :
    (wall e c b).eval (-MonomialChart.logs (Mixed.tail x)) =
      b + ∑ i, (c i : ℝ) * (-Real.log ‖(relabel e).map x i‖) := by
  let f := fun i => (c i : ℝ) * (-Real.log ‖(relabel e).map x i‖)
  change _ = b + ∑ i, f i
  have hleft (i : Fin (ordinary e)) : f (numbering e (.inl i)) = 0 := by
    unfold f
    rw [hc _ (by simp [left])]
    simp
  have hright (i : Fin (logs e)) : (relabel e).map x (numbering e (.inr i)) = x (.inr i) :=
    (relabel e).at_index x (.inr i)
  rw [← Equiv.sum_comp (numbering e) f, Fintype.sum_sum_type]
  simp only [hleft, Finset.sum_const_zero, zero_add, f, hright]
  rfl

end

end SharpLN.Annular.Refinement
