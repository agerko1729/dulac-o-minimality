module

public import SharpPeriods.Partition
public import SharpLN.PolynomialPatches
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

/-!
# Existence and size of the common partition in §4.6

Use the sign tower to show the lower bound has finite witnesses in
every dimension, with an explicit upper bound on their numbers of classes.
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpLN.Delineation SharpLN.SmoothSA

namespace SharpPeriods

variable {n : ℕ}

private def classes (t : Finset (Pol n)) : Setoid (Slots n) where
  r x y := y ∈ region t x
  iseqv := ⟨reg_refl t, reg_symm, reg_trans⟩

private theorem cylindrical_classes (k : ℕ) (t : Finset (Pol (k + 1)))
    (ht : SharpLN.Delineation.Cylindrical t) : Cylindrical k (classes t) := by
  induction k with
  | zero =>
    intro x
    have h := (ht.connected (fun _ => x)).image (fun v => v 0) (continuous_apply 0).continuousOn
    have he : (fun v : Slots 1 => v 0) '' region t (fun _ => x) =
        {y : ℝ | (classes t).r (fun _ => x) (fun _ => y)} := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        have : (fun _ : Fin 1 => v 0) = v := funext fun i => congrArg v (Subsingleton.elim _ _)
        change (fun _ : Fin 1 => v 0) ∈ region t (fun _ => x)
        rwa [this]
      · exact fun hy => ⟨fun _ => y, hy, rfl⟩
    rwa [he] at h
  | succ k ih =>
    cases ht with
    | @step _ D s t hs hp h =>
      refine ⟨classes t, ⟨?_, ?_⟩, ih t h⟩
      · intro x y hxy
        change y ∈ region (tower s D t) x at hxy
        rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y] at hxy
        exact (tower_iff.mp hxy).1
      · exact fun {x y} hxy z => tower_lift hs hp (h.connected x) hxy z

private theorem class_count (t : Finset (Pol n)) {D : ℕ} (ht : ListBound t D) :
    Finite (Quotient (classes t)) ∧ Nat.card (Quotient (classes t)) ≤ (D + 2) ^ (3 * n + 1) := by
  obtain ⟨hf, hcard⟩ := encard_le_coe_iff_finite_ncard_le.mp (region_count ht)
  let f : Quotient (classes t) → range (region t) :=
    Quotient.lift (fun x => ⟨_, mem_range_self x⟩) (fun _ _ h => Subtype.ext (reg_eq h))
  have hi : Function.Injective f := by
    intro u v
    refine Quotient.inductionOn₂ u v ?_
    intro x y h
    apply Quotient.sound
    change y ∈ region t x
    rw [show region t x = region t y from congrArg Subtype.val h]
    exact reg_refl t y
  let _ := hf.to_subtype
  exact ⟨Finite.of_injective f hi, (Nat.card_le_card_of_injective f hi).trans hcard⟩

private def nodePoly (i j : Fin n) : Pol n :=
  if i = j then C 2 * X j - 1 else X j - C 4 * X i * (1 - X i)

private theorem node_eval (x : Slots n) (i j : Fin n) : eval x (nodePoly i j) = test x i j := by
  by_cases h : i = j <;> simp [nodePoly, test, logistic, h]

private theorem node_degree (i j : Fin n) : (nodePoly i j).totalDegree ≤ 2 := by
  unfold nodePoly
  split
  · refine (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans (by simp)) (by simp))
  · refine (totalDegree_sub ..).trans (max_le (by simp) ((totalDegree_mul ..).trans ?_))
    exact add_le_add ((totalDegree_mul ..).trans (by simp : _ ≤ 1))
      ((totalDegree_sub ..).trans (by simp : _ ≤ 1))

private def nodes (n : ℕ) : Finset (Pol n) :=
  Finset.univ.image (fun ij : Fin n × Fin n => nodePoly ij.1 ij.2)

private theorem nodes_bound (hn : 2 ≤ n) : ListBound (nodes n) (n ^ 2) := by
  constructor
  · exact Finset.card_image_le.trans (by simp [pow_two])
  · intro p hp
    obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hp
    exact (node_degree ..).trans (by nlinarith)

private theorem nodes_compatible {t : Finset (Pol n)} (ht : nodes n ⊆ t) : Compatible (classes t) := by
  intro x y hxy i j
  have hm : nodePoly i j ∈ nodes n := Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩
  have h := (hxy _ (ht hm)).2
  rw [node_eval, node_eval] at h
  simp only [nodeFiber_ncard, h]

/-- The quadratic family admits a finite common cylindrical partition in
every dimension. The sign tower bounds the number of its classes above,
and the logistic iterations bound that number below. -/
theorem partition_exists (k : ℕ) :
    ∃ S : Setoid (Slots (k + 2)), Finite (Quotient S) ∧ Cylindrical (k + 1) S ∧ Compatible S ∧
      2 ^ (2 ^ k) ≤ Nat.card (Quotient S) ∧
      Nat.card (Quotient S) ≤ ((k + 2) ^ 2 + 2) ^ ((10 ^ (k + 2) + 2) * (3 * (k + 2) + 1)) := by
  obtain ⟨t, ht, hb, hc⟩ := cylindrical (nodes (k + 2)) (nodes_bound (by omega))
  obtain ⟨hf, hcard⟩ := class_count t hb
  let _ := hf
  have h₁ := cylindrical_classes (k + 1) t hc
  have h₂ := nodes_compatible ht
  exact ⟨classes t, hf, h₁, h₂, partition_lower_bound k _ h₁ h₂,
    hcard.trans (patchPrice (k + 2) ((k + 2) ^ 2))⟩

end SharpPeriods
