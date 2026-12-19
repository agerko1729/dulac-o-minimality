module

public import PeriodConnection.Shift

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


variable {U : ℕ → Submodule ℝ V}

theorem word_aux (ha : GeneralPosition A) (hw : ∀ j, Shift U (w j)) (l : List κ) :
    ∀ (d : ℕ) (s : Finset ι) (t : Finset κ) (v : ι → V), Links A w U d v →
      (∀ i ∉ s, v i ∈ U d) → (∀ j ∈ t, ∑ i, A i j • v i ∈ U d) →
      s.card ≤ t.card + l.length → ∀ i, (l.map w).prod • v i ∈ U (d+l.length) := by
  induction l with
  | nil =>
    intro d s t v _ hs ht hn i
    simpa using ha.1.eliminate_mem (U d) (by simpa using hn) v hs ht i
  | cons j l ih =>
    intro d s t v hv hs ht hn i
    simp only [List.length_cons] at hn
    let S := U (d+1+l.length)
    let y := fun k => (l.map w).prod • (w k • v i)
    have outer (k : κ) (hc : s.card ≤ (insert k t).card + l.length) : y k ∈ S := by
      apply ih (d+1) s (insert k t) _ (hv.scale (hw k))
      · exact fun u hu => hw k _ _ (hs u hu)
      · intro u hu
        rw [scaled]
        rcases mem_insert.mp hu with rfl | hu
        · exact hv.col _
        · exact hw k _ _ (ht u hu)
      · exact hc
    have inner (a : ι) (ha' : a ∈ s) :
        (l.map w).prod • ((∑ k, A a k • w k) • v i) ∈ S := by
      have hw' := Shift.combination (A := A) hw a
      apply ih (d+1) (s.erase a) t _ (hv.scale hw')
      · intro u hu
        by_cases he' : u = a
        · subst u
          exact hv.row a
        · have hu' : u ∉ s := fun h => hu (mem_erase.mpr ⟨he', h⟩)
          exact hw' _ _ (hs u hu')
      · intro u hu
        rw [scaled]
        exact hw' _ _ (ht u hu)
      · have hc := card_erase_add_one ha'
        omega
    have hb : y j ∈ S := by
      by_cases he : s.card ≤ t.card
      · exact outer j (by have := card_le_card (subset_insert j t); omega)
      refine ha.2.eliminate_mem S (show t.card ≤ s.card by omega) y
        (fun k hk => outer k (by rw [card_insert_of_notMem hk]; omega)) ?_ j
      intro a ha'
      have hh : ∑ k, A a k • y k = (l.map w).prod • ((∑ k, A a k • w k) • v i) := by
        rw [Finset.sum_smul, Finset.smul_sum]
        simp only [smul_assoc]
        exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
      change (∑ k, A a k • y k) ∈ S
      rw [hh]
      exact inner a ha'
    have he : d + 1 + l.length = d + (l.length + 1) := by omega
    simpa only [S, y, List.length_cons, List.map_cons, List.prod_cons, mul_comm (w j),
      mul_smul, he] using hb

theorem word_mem (ha : GeneralPosition A) (hw : ∀ j, Shift U (w j))
    {v : ι → V} (hv : Links A w U 0 v) (l : List κ) (hl : Fintype.card ι ≤ l.length) (i : ι) :
    (l.map w).prod • v i ∈ U l.length := by
  simpa only [zero_add] using word_aux ha hw l 0 univ ∅ v hv (by simp) (by simp) (by simpa using hl) i

end SharpPeriods.Connection
