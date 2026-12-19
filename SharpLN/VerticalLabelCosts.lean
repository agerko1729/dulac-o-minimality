module

public import SharpLN.VerticalLabels
public import SharpLN.FormulaCopy
public import SharpLN.FormulaSigns

@[expose] public section

/-!
# Fixed costs for fiber boundaries and right-hand labels (§9.3)

An interval test uses two additional heights and just one
occurrence of the input set. Interior in a vertical fiber
is the conjunction of membership and the two one-sided tests.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n F D : ℕ} {A : Assignment} {X : Set (RealSpace (n+1))}

namespace HeightTest

def less (i j : Fin n) : Set (RealSpace n) := {x | x i < x j}

theorem less_cost (i j : Fin n) : Cost A n (less i j) (n+1) 3 := by
  let p : MvPolynomial (Fin n) ℝ := .X j - .X i
  have hd : p.totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  have he : less i j = {x | 0 < MvPolynomial.eval x p} := by ext; simp [less, p]
  rw [he]
  exact (Formula.positive_cost p).enlarge le_rfl (by omega)

/-- Read the base and last height, discarding two intervening
real parameters. -/
def probe (n : ℕ) : Fin (n+1) → Formula.Arg (n+1+1+1) :=
  Fin.snoc (fun i => .inl i.castSucc.castSucc.castSucc) (.inl (Fin.last _))

theorem probe_eq (y : RealSpace (n+1)) (b t : ℝ) :
    Formula.args (probe n) (Fin.snoc (Fin.snoc y b) t) = Fin.snoc (Fin.init y) t := by
  refine funext (Fin.lastCases ?_ (fun i => ?_))
  · simp [Formula.args, probe]
  · simp [Formula.args, probe, Fin.init]

def intervalSubset (X : Set (RealSpace (n+1))) (i j : Fin (n+1+1)) :
    Set (RealSpace (n+1+1)) :=
  {z | Ioo (z i) (z j) ⊆ fiber X (Fin.init (Fin.init z))}

theorem intervalSubset_cost (hn : n+1 ≤ F) (h : Cost A (n+1) X F D) (i j : Fin (n+1+1)) :
    Cost A (n+1+1) (intervalSubset X i j) (F+n+4) (D+8) := by
  let k := Fin.last (n+1+1)
  have he : intervalSubset X i j = Formula.forallLast
      ((less i.castSucc k ∩ less k j.castSucc)ᶜ ∪ Formula.args (probe n) ⁻¹' X) := by
    ext z
    have hprobe (u : ℝ) := probe_eq (Fin.init z) (z (Fin.last _)) u
    simp only [Fin.snoc_init_self] at hprobe
    simp only [intervalSubset, Formula.forallLast, mem_ofPred_eq, mem_union, mem_compl_iff,
      mem_inter_iff, mem_preimage, less, k, Fin.snoc_castSucc, Fin.snoc_last, hprobe]
    exact forall_congr' fun _ => imp_iff_not_or
  rw [he]
  exact (Formula.forallLast_cost
    (((less_cost _ _).inter (less_cost _ _)).compl.union
    (Formula.pullback h hn (probe n)))).enlarge (by omega) (by omega)

end HeightTest

open HeightTest

def leftLabel (X : Set (RealSpace (n+1))) : Set (RealSpace (n+1)) :=
  {y | ∃ t, t < y (Fin.last n) ∧ Ioo t (y (Fin.last n)) ⊆ fiber X (Fin.init y)}

theorem rightLabel_cost (hn : n+1 ≤ F) (h : Cost A (n+1) X F D) :
    Cost A (n+1) (rightLabel X) (F+n+4) (D+11) := by
  let i := (Fin.last n).castSucc
  let j := Fin.last (n+1)
  have he : rightLabel X = Formula.existsLast (less i j ∩ intervalSubset X i j) := by
    ext y
    simp [rightLabel, Formula.existsLast, less, intervalSubset, i, j]
  rw [he]
  exact (Formula.existsLast_cost ((less_cost i j).inter
    (intervalSubset_cost hn h i j))).enlarge (by omega) (by omega)

theorem leftLabel_cost (hn : n+1 ≤ F) (h : Cost A (n+1) X F D) :
    Cost A (n+1) (leftLabel X) (F+n+4) (D+11) := by
  let j := (Fin.last n).castSucc
  let i := Fin.last (n+1)
  have he : leftLabel X = Formula.existsLast (less i j ∩ intervalSubset X i j) := by
    ext y
    simp [leftLabel, Formula.existsLast, less, intervalSubset, i, j]
  rw [he]
  exact (Formula.existsLast_cost ((less_cost i j).inter
    (intervalSubset_cost hn h i j))).enlarge (by omega) (by omega)

def fiberInterior (X : Set (RealSpace (n+1))) : Set (RealSpace (n+1)) :=
  {y | y (Fin.last n) ∈ interior (fiber X (Fin.init y))}

theorem fiberInterior_eq : fiberInterior X = X ∩ leftLabel X ∩ rightLabel X := by
  ext y
  have hm : y (Fin.last n) ∈ fiber X (Fin.init y) ↔ y ∈ X := by simp [fiber]
  simp only [fiberInterior, mem_ofPred_eq, mem_interior_iff_mem_nhds,
    mem_nhds_iff_exists_Ioo_subset, mem_inter_iff, ← hm, leftLabel, rightLabel]
  constructor
  · rintro ⟨a,b,ht,h⟩
    exact ⟨⟨h ht, a, ht.1, fun _ hu => h ⟨hu.1, hu.2.trans ht.2⟩⟩,
      b, ht.2, fun _ hu => h ⟨ht.1.trans hu.1,hu.2⟩⟩
  · rintro ⟨⟨ht,a,ha,h⟩,b,hb,h'⟩
    refine ⟨a,b,⟨ha,hb⟩,fun u hu => ?_⟩
    rcases lt_trichotomy u (y (Fin.last n)) with hh | rfl | hh
    · exact h ⟨hu.1,hh⟩
    · exact ht
    · exact h' ⟨hh,hu.2⟩

theorem fiberInterior_cost (hn : n+1 ≤ F) (h : Cost A (n+1) X F D) :
    Cost A (n+1) (fiberInterior X) (F+n+4) (3*D+22) := by
  rw [fiberInterior_eq]
  exact ((h.inter (leftLabel_cost hn h)).inter (rightLabel_cost hn h)).enlarge (by omega) (by omega)

theorem boundaryHeights_cost (hn : n+1 ≤ F) (h : Cost A (n+1) X F D) :
    Cost A (n+1) (boundaryHeights X) (F+n+4) (6*D+44) := by
  have he : boundaryHeights X = (fiberInterior Xᶜ)ᶜ ∩ (fiberInterior X)ᶜ := by
    ext y
    have hh : fiber Xᶜ (Fin.init y) = (fiber X (Fin.init y))ᶜ := rfl
    simp only [boundaryHeights, fiberInterior, mem_ofPred_eq, mem_compl_iff, mem_inter_iff,
      hh, interior_compl, frontier, mem_sdiff, not_not]
  rw [he]
  exact ((fiberInterior_cost hn h.compl).compl.inter (fiberInterior_cost hn h).compl).enlarge
    (by omega) (by omega)

end

end SharpLN.Presentation
