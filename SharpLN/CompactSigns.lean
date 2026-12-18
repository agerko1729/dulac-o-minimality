module

public import SharpLN.CompactProducts
public import SharpLN.PolyLevels
import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

/-!
# Polynomial sign costs for supports of compact presentations

Bound both the number of distinct sign tests and their maximal total
degree. These bounds add under intersection and are preserved when
pulling back along a coordinate projection.
-/

namespace SharpLN.Presentation

open LN Filtration FiberDescent Set TopologicalSpace MvPolynomial

set_option autoImplicit false

noncomputable section

abbrev Signs {n : ℕ} (S : Set (RealSpace n)) (D : ℕ) := SignBudget id S D

variable {n m D d : ℕ} {S T : Set (RealSpace n)}

theorem Signs.mono (h : Signs S D) (hd : D ≤ d) : Signs S d := by
  obtain ⟨p, hc, hp, he⟩ := h
  exact ⟨p, hc.trans hd, fun i hi => (hp i hi).trans hd, he⟩

theorem Signs.inter (hs : Signs S D) (ht : Signs T d) : Signs (S ∩ T) (D+d) := by
  classical
  obtain ⟨p, hp, hpd, hpt⟩ := hs
  obtain ⟨q, hq, hqd, hqt⟩ := ht
  refine ⟨p ∪ q, (Finset.card_union_le _ _).trans (by omega), ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact (hpd z h).trans (by omega)
    · exact (hqd z h).trans (by omega)
  · intro x y h
    exact and_congr (hpt x y fun z hz => h z (Finset.mem_union_left q hz))
      (hqt x y fun z hz => h z (Finset.mem_union_right p hz))

theorem Signs.preimage (hs : Signs S D) (e : Fin n ↪ Fin m) :
    Signs (project e ⁻¹' S) D := by
  classical
  obtain ⟨p, hc, hd, hs⟩ := hs
  refine ⟨p.image (rename e), Finset.card_image_le.trans hc, ?_, ?_⟩
  · intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    exact (totalDegree_rename_le _ _).trans (hd q hq)
  · intro x y h
    apply hs
    intro q hq
    simpa only [id_eq, eval_rename, project] using h _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)

theorem Signs.product {K : Compact n} {L : Compact m} (hs : Signs (K : Set (RealSpace n)) D)
    (ht : Signs (L : Set (RealSpace m)) d) :
    Signs (Presentation.product K L : Set (RealSpace (n+m))) (D+d) := by
  have he : (Presentation.product K L : Set (RealSpace (n+m))) =
      project (left n m) ⁻¹' (K : Set (RealSpace n)) ∩
        project (right n m) ⁻¹' (L : Set (RealSpace m)) :=
    Set.ext (mem_product K L)
  rw [he]
  exact (hs.preimage _).inter (ht.preimage _)

private theorem signs_linear {k : ℕ} (p : Fin k → MvPolynomial (Fin n) ℝ)
    (hd : ∀ j, (p j).totalDegree ≤ 1) :
    Signs {x | ∀ j, eval x (p j) ≤ 0} (k+1) := by
  classical
  refine ⟨Finset.univ.image p, Finset.card_image_le.trans ?_, ?_, ?_⟩
  · simp
  · intro q hq
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact (hd j).trans (by omega)
  · intro x y h
    apply forall_congr'
    intro j
    have hj := (h (p j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))).1
    simpa only [id_eq, not_lt] using not_congr hj

/-- A box of upper and lower bounds on affine polynomial tests. -/
theorem signs_bounds {k : ℕ} (p : Fin k → MvPolynomial (Fin n) ℝ)
    (hd : ∀ j, (p j).totalDegree ≤ 1) (a b : RealSpace k) :
    Signs {x | (fun j => eval x (p j)) ∈ Icc a b} (2*k+2) := by
  have lo := signs_linear (fun j => C (a j) - p j) (fun j =>
    (totalDegree_sub _ _).trans (max_le (by simp) (hd j)))
  have hi := signs_linear (fun j => p j - C (b j)) (fun j =>
    (totalDegree_sub _ _).trans (max_le (hd j) (by simp)))
  have he : {x | (fun j => eval x (p j)) ∈ Icc a b} =
      {x | ∀ j, eval x (C (a j) - p j) ≤ 0} ∩
      {x | ∀ j, eval x (p j - C (b j)) ≤ 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_Icc, eval_sub, eval_C, sub_nonpos]
    rfl
  rw [he]
  exact (lo.inter hi).mono (by omega)

theorem signs_box (a b : RealSpace n) : Signs (Icc a b) (2*n+2) := by
  have h := signs_bounds (X : Fin n → MvPolynomial (Fin n) ℝ) (by simp) a b
  have he : {x : RealSpace n | (fun j => eval x (X j)) ∈ Icc a b} = Icc a b := by
    ext x
    simp only [mem_ofPred_eq, eval_X]
  rwa [he] at h

end

end SharpLN.Presentation
