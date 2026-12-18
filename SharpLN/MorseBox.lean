module

public import SharpLN.MorseLevel
public import SharpLN.PolyLevels
public import Mathlib.Topology.Order.Compact
import SharpLN.PolyMinima
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Polynomial barriers on open rectangles

The coefficients of the barrier may depend on the compact sample,
while its degree is twice the dimension. There is no aspect ratio
or lower bound on side lengths.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Morse

open Set Function MvPolynomial Filter
open scoped Topology

noncomputable section

variable {n : ℕ}

def box (a b : R n) : Set (R n) := {x | ∀ i, a i < x i ∧ x i < b i}

theorem box_open (a b : R n) : IsOpen (box a b) := by
  unfold box
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)

def wall (a b : R n) : MvPolynomial (Fin n) ℝ :=
  ∏ i, (X i - C (a i)) * (C (b i) - X i)

theorem wall_degree (a b : R n) : (wall a b).totalDegree ≤ 2*n := by
  unfold wall
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum fun i _ =>
      (totalDegree_mul _ _).trans ((Nat.add_le_add
        (totalDegree_sub _ _) (totalDegree_sub _ _)).trans (by simp))
    _ = _ := by simp [mul_comm]

theorem barrier {a b : R n} {k : ℕ} (x : Fin k → box a b) :
    ∃ (K : Set (box a b)) (p : MvPolynomial (Fin n) ℝ),
      IsCompact K ∧ p.totalDegree ≤ 2*n ∧
      (∀ i, x i ∈ K ∧ 0 < eval (x i).val p) ∧
      (∀ y ∈ K, 0 ≤ eval y.val p ∧ (0 < eval y.val p → y ∈ interior K)) := by
  let w := wall a b
  have hw (y : R n) : eval y w = ∏ i, (y i - a i) * (b i - y i) := by
    simp [w, wall]
  have hp (y : box a b) : 0 < eval y.val w := by
    rw [hw]
    exact Finset.prod_pos fun i _ => mul_pos (sub_pos.mpr (y.prop i).1) (sub_pos.mpr (y.prop i).2)
  have hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r < eval (x i).val w :=
    (eventually_all.mpr (fun i => eventually_lt_nhds (hp (x i)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hs⟩ := (eventually_mem_nhdsWithin.and hs).exists
  let L := Icc a b ∩ {y | r ≤ eval y w}
  have hL : IsCompact L :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (Minima.eval_cont w))
  have sub : L ⊆ box a b := by
    intro y hy i
    have hpos : 0 < eval y w := lt_of_lt_of_le hr hy.2
    rw [hw] at hpos
    have hi := Finset.prod_ne_zero_iff.mp hpos.ne' i (Finset.mem_univ i)
    have h := mul_ne_zero_iff.mp hi
    exact ⟨lt_of_le_of_ne (hy.1.1 i) (sub_ne_zero.mp h.1).symm,
      lt_of_le_of_ne (hy.1.2 i) (sub_ne_zero.mp h.2).symm⟩
  let K : Set (box a b) := Subtype.val ⁻¹' L
  have hk : IsCompact K := by
    rw [Subtype.isCompact_iff, show Subtype.val '' K = L from
      image_preimage_eq_of_subset (by simpa using sub)]
    exact hL
  let p := w - C r
  have he (y : box a b) : y ∈ K ↔ 0 ≤ eval y.val p := by
    have hc : y.val ∈ Icc a b := ⟨fun i => (y.prop i).1.le, fun i => (y.prop i).2.le⟩
    simp [K, L, p, hc]
  refine ⟨K, p, hk, (totalDegree_sub _ _).trans (max_le (wall_degree a b) (by simp)), ?_, ?_⟩
  · intro i
    have hv : 0 < eval (x i).val p := by simpa [p] using hs i
    exact ⟨(he _).mpr hv.le, hv⟩
  · intro y hy
    refine ⟨(he _).mp hy, fun hpos => ?_⟩
    exact interior_maximal (fun z hz => (he z).mpr (le_of_lt hz))
      (isOpen_lt continuous_const ((Minima.eval_cont p).comp continuous_subtype_val)) hpos

end
end SharpLN.Morse
