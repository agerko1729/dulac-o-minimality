module

public import SharpLN.CompactPatches
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

/-!
# Strict polynomial conditions on a compact graph source

Represent finitely many strict polynomial inequalities by a single
positive test. Its closed upper and lower levels have sign cost
at most the sum of the degrees plus the number of tests.
-/

namespace SharpLN.Presentation

open LN Filtration Set TopologicalSpace MeasureTheory MvPolynomial

set_option autoImplicit false

noncomputable section

variable {n m k F D d c : ℕ} {R : Blocks} {E : ℕ → ℕ}

theorem Signs.compl {S : Set (RealSpace n)} (h : Signs S D) : Signs Sᶜ D := by
  obtain ⟨p, hc, hd, hp⟩ := h
  exact ⟨p, hc, hd, fun x y h => not_congr (hp x y h)⟩

theorem Signs.union {S T : Set (RealSpace n)} (h : Signs S D) (h' : Signs T d) :
    Signs (S ∪ T) (D+d) := by
  rw [← compl_compl (S ∪ T), compl_union]
  exact (h.compl.inter h'.compl).compl

theorem LevelCosts.min {f g : RealSpace n → ℝ} (hf : LevelCosts f d) (hg : LevelCosts g c) :
    LevelCosts (fun x => Min.min (f x) (g x)) (d+c) := by
  refine ⟨hf.continuous.min hg.continuous, fun r => ?_, fun r => ?_⟩
  · have he : {x | Min.min (f x) (g x) ≤ r} = {x | f x ≤ r} ∪ {x | g x ≤ r} :=
      Set.ext (fun x => show Min.min (f x) (g x) ≤ r ↔ _ from min_le_iff)
    rw [he]
    exact (hf.lower r).union (hg.lower r)
  · have he : {x | r ≤ Min.min (f x) (g x)} = {x | r ≤ f x} ∩ {x | r ≤ g x} :=
      Set.ext (fun x => show r ≤ Min.min (f x) (g x) ↔ _ from le_min_iff)
    rw [he]
    exact (hf.upper r).inter (hg.upper r)

private theorem signs_nonpos (p : MvPolynomial (Fin n) ℝ) :
    Signs {x | eval x p ≤ 0} (p.totalDegree+1) := by
  refine ⟨{p}, by simp, by simp, ?_⟩
  intro x y h
  simpa only [not_lt, id_eq, mem_ofPred_eq] using not_congr (h p (Finset.mem_singleton_self _)).1

theorem levels_polynomial (p : MvPolynomial (Fin n) ℝ) :
    LevelCosts (fun x => eval x p) (p.totalDegree+1) := by
  refine ⟨p.continuous_eval, fun r => ?_, fun r => ?_⟩
  · have h := signs_nonpos (p - C r)
    simp only [eval_sub, eval_C, sub_nonpos] at h
    exact h.mono (Nat.add_le_add_right (totalDegree_sub_C_le _ _) 1)
  · have h := signs_nonpos (C r - p)
    simp only [eval_sub, eval_C, sub_nonpos] at h
    exact h.mono (Nat.add_le_add_right ((totalDegree_sub _ _).trans (by simp)) 1)

/-- Minimum of one and the values of the listed tests. -/
def testsMin : List (MvPolynomial (Fin n) ℝ) → RealSpace n → ℝ
  | [], _ => 1
  | p :: ps, x => min (eval x p) (testsMin ps x)

theorem testsMin_pos (ps : List (MvPolynomial (Fin n) ℝ)) (x : RealSpace n) :
    0 < testsMin ps x ↔ ∀ p ∈ ps, 0 < eval x p := by
  induction ps with
  | nil => simp [testsMin]
  | cons p ps ih => simp [testsMin, ih]

theorem testsMin_levels (ps : List (MvPolynomial (Fin n) ℝ)) :
    LevelCosts (testsMin ps) (ps.map (fun p => p.totalDegree + 1)).sum := by
  induction ps with
  | nil =>
    refine ⟨continuous_const, fun r => ?_, fun r => ?_⟩ <;>
      exact ⟨∅, by simp, by simp, fun _ _ _ => Iff.rfl⟩
  | cons p ps ih => exact (levels_polynomial p).min ih

/-- The missing frontier estimate for finitely many strict
polynomial inequalities on a compact source. -/
theorem SourceEstimate.polynomial_missing (h : SourceEstimate R E) {K : Compact (k+m)}
    (hs : sources R (k+m) (K : Set (RealSpace (k+m))) F D)
    (ps : List (MvPolynomial (Fin (k+m)) ℝ))
    (X : Set (RealSpace (k+m))) (hX : X = {x ∈ K | ∀ p ∈ ps, 0 < eval x p})
    (hd : dimH X ≤ m) :
    volume (project (firstIndex k m) '' (closure X \ X)) = 0 := by
  have he : X = patch K (testsMin ps) := by
    rw [hX]
    ext x
    exact and_congr_right fun _ => (testsMin_pos ps x).symm
  rw [he] at hd ⊢
  exact h.patch_missing hs (testsMin_levels ps) hd

end

end SharpLN.Presentation
