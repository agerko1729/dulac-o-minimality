module

public import PeriodElimination.Transfer
public import Mathlib.Analysis.Polynomial.CauchyBound

@[expose] public section

/-!
# A tail where all integer sign tests are constant
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Elimination

open scoped BigOperators

open SharpLN.Delineation SharpPeriods.Height Finset MvPolynomial Set

abbrev line := uniqueAlgEquiv ℝ (Fin 1)

variable {p : Base (Fin 1)} {b : ℕ}

theorem abs_coeff (h : Bound p b) (i : ℕ) :
    |(line p).coeff i| ≤ (b : ℝ) ∧ ((line p).coeff i ≠ 0 → 1 ≤ |(line p).coeff i|) := by
  have hc : (line p).coeff i = p.coeff (Finsupp.single 0 i) := coeff_uniqueAlgEquiv ..
  obtain ⟨z,hz,ha⟩ := h.coefficient (Finsupp.single 0 i)
  rw [hc,hz,← Int.cast_abs,← Int.natCast_natAbs]
  refine ⟨by exact_mod_cast ha,fun he => ?_⟩
  have hne : z ≠ 0 := by exact_mod_cast he
  exact_mod_cast (show 1 ≤ z.natAbs by omega)

theorem line_bound (h : Bound p b) (hp : p ≠ 0) :
    (line p).cauchyBound ≤ (b : NNReal) + 1 := by
  have hn : line p ≠ 0 := (map_ne_zero_iff _ line.injective).mpr hp
  have hv := (abs_coeff h (line p).natDegree).2 (Polynomial.leadingCoeff_ne_zero.mpr hn)
  have hd : 1 ≤ ‖(line p).leadingCoeff‖₊ := by
    apply NNReal.coe_le_coe.mp
    exact hv
  unfold Polynomial.cauchyBound
  apply add_le_add_left
  refine (div_le_self (by positivity) hd).trans (Finset.sup_le fun i _ => ?_)
  apply NNReal.coe_le_coe.mp
  exact (abs_coeff h i).1

theorem no_root (h : Bound p b) (hp : p ≠ 0) (x : ℝ) (hx : (b : ℝ)+1 ≤ x) :
    eval (fun _ => x) p ≠ 0 := by
  intro hn
  have he : (line p).eval x = eval (fun _ => x) p := eval₂_const_uniqueAlgEquiv
  have hd := Polynomial.IsRoot.norm_lt_cauchyBound
    ((map_ne_zero_iff _ line.injective).mpr hp) (he.trans hn)
  have ht : |x| < (b : ℝ)+1 := NNReal.coe_lt_coe.mpr (hd.trans_le (line_bound h hp))
  exact ht.not_ge (hx.trans (le_abs_self x))

theorem tail_sign (h : Bound p b) {x y : ℝ} (hx : (b : ℝ)+1 ≤ x) (hy : (b : ℝ)+1 ≤ y) :
    (0 < eval (fun _ => x) p ↔ 0 < eval (fun _ => y) p) ∧
      (eval (fun _ => x) p = 0 ↔ eval (fun _ => y) p = 0) := by
  by_cases hp : p = 0
  · simp [hp]
  let f := fun t : ℝ => eval (fun _ => t) p
  have hf : Continuous f := p.continuous_eval.comp (continuous_pi fun _ => continuous_id)
  have go (v w : ℝ) (hv : (b : ℝ)+1 ≤ v) (hw : (b : ℝ)+1 ≤ w) (hfv : 0 < f v) : 0 < f w := by
    by_contra! hfw
    obtain ⟨z,hz,he⟩ := isPreconnected_Ici.intermediate_value
      (show w ∈ Set.Ici ((b : ℝ)+1) from hw) hv hf.continuousOn ⟨hfw,hfv.le⟩
    exact no_root h hp z hz he
  exact ⟨⟨go x y hx hy,go y x hy hx⟩,iff_of_false (no_root h hp x hx) (no_root h hp y hy)⟩

end SharpPeriods.Elimination
