module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Elimination against a full-rank rectangular matrix

Test all minors by injections indexing their columns. Over a
real module, rows supported inside a small set can be recovered
from the linear combinations indexed by a larger set of columns.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset


variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def Minors (A : Matrix ι κ ℝ) : Prop :=
  ∀ (s : Finset ι) (f : s ↪ κ), (A.submatrix (fun x : s => x.val) f).det ≠ 0

def GeneralPosition (A : Matrix ι κ ℝ) : Prop := Minors A ∧ Minors A.transpose

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem square_elimination {B : Matrix ι ι ℝ} (hb : B.det ≠ 0)
    (v : ι → V) (h : ∀ j, ∑ i, B i j • v i = 0) (k : ι) : v k = 0 := by
  have hz : ∑ j, B.adjugate j k • (∑ i, B i j • v i) = 0 := by simp [h]
  simp only [Finset.smul_sum, smul_smul] at hz
  rw [Finset.sum_comm] at hz
  have he (i : ι) : ∑ j, B.adjugate j k * B i j = if i = k then B.det else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using
      congrFun (congrFun (Matrix.mul_adjugate B) i) k
  simp only [← Finset.sum_smul, he, ite_smul, zero_smul] at hz
  simp only [Finset.sum_ite_eq', mem_univ, ite_true] at hz
  have hh := congrArg (B.det⁻¹ • ·) hz
  simpa [smul_smul, hb] using hh

omit [Fintype κ] [DecidableEq κ] in
/-- Vanishing can be tested by summing over the full row set,
if the other rows are already zero. -/
theorem Minors.eliminate {A : Matrix ι κ ℝ} (ha : Minors A)
    {s : Finset ι} {t : Finset κ} (hc : s.card ≤ t.card) (v : ι → V)
    (hs : ∀ i ∉ s, v i = 0) (ht : ∀ j ∈ t, ∑ i, A i j • v i = 0) (k : ι) : v k = 0 := by
  by_cases hk : k ∈ s
  swap; exact hs k hk
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hc : Fintype.card s ≤ Fintype.card t)
  let e : s ↪ κ := ⟨fun i => (f i).val, Subtype.val_injective.comp f.injective⟩
  refine square_elimination (ha s e) (fun i : s => v i.val) ?_ ⟨k, hk⟩
  intro j
  change (∑ i : s, A i.val (e j) • v i.val) = 0
  rw [← Finset.sum_subtype s (fun _ => Iff.rfl) (fun i => A i (e j) • v i)]
  rw [Finset.sum_subset (subset_univ s) (fun i _ hi => by simp [hs i hi])]
  exact ht _ (f j).property

end SharpPeriods.Connection
