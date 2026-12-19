module

public import PeriodConnection.Independence
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-!
# A degree bound for a diagonal matrix of polynomials

Row and column relations annihilate every product of as many
weights as rows. In the induction, a weight activates one more
column. A linear combination from a row instead deletes that
row. The transpose criterion handles an already active column.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {R V : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup V] [Module R V]
    [Module ℝ V] [IsScalarTower ℝ R V] [SMulCommClass ℝ R V]
    {A : Matrix ι κ ℝ} {w : κ → R}


variable {U : ℕ → Submodule ℝ V} {d : ℕ}

omit [Fintype κ] [DecidableEq κ] in
theorem Minors.eliminate_mem (ha : Minors A) {s : Finset ι} {t : Finset κ} (S : Submodule ℝ V)
    (hc : s.card ≤ t.card) (v : ι → V) (hs : ∀ i ∉ s, v i ∈ S)
    (ht : ∀ j ∈ t, ∑ i, A i j • v i ∈ S) (k : ι) : v k ∈ S := by
  have he (x : V) : S.mkQ x = 0 ↔ x ∈ S := Submodule.Quotient.mk_eq_zero _
  apply (he _).mp
  refine ha.eliminate hc (fun i => S.mkQ (v i)) (fun i hi => (he _).mpr (hs i hi)) ?_ k
  intro j hj
  simpa only [map_sum, map_smul] using (he _).mpr (ht j hj)

/-- Multiplication by a weight moves up one degree. -/
def Shift (U : ℕ → Submodule ℝ V) (r : R) := ∀ d v, v ∈ U d → r • v ∈ U (d+1)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] [SMulCommClass ℝ R V] in
theorem Shift.combination (hw : ∀ j, Shift U (w j)) (i : ι) :
    Shift U (∑ j, A i j • w j) := by
  intro d v hv
  rw [Finset.sum_smul]
  exact Submodule.sum_mem _ (fun j _ => by rw [smul_assoc]; exact (U _).smul_mem _ (hw j d v hv))

structure Links (A : Matrix ι κ ℝ) (w : κ → R) (U : ℕ → Submodule ℝ V) (d : ℕ) (v : ι → V) :
    Prop where
  row : ∀ i, (∑ j, A i j • w j) • v i ∈ U (d+1)
  col : ∀ j, w j • (∑ i, A i j • v i) ∈ U (d+1)

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Algebra ℝ R] [IsScalarTower ℝ R V] in
theorem scaled (r : R) (v : ι → V) (j : κ) :
    (∑ i, A i j • (r • v i)) = r • (∑ i, A i j • v i) := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

omit [DecidableEq ι] [DecidableEq κ] [IsScalarTower ℝ R V] in
theorem Links.scale {v : ι → V} (h : Links A w U d v) {r : R} (hr : Shift U r) :
    Links A w U (d+1) (fun i => r • v i) := by
  constructor
  · intro i
    rw [smul_comm]
    exact hr _ _ (h.row i)
  · intro j
    rw [scaled, smul_comm]
    exact hr _ _ (h.col j)

end SharpPeriods.Connection
