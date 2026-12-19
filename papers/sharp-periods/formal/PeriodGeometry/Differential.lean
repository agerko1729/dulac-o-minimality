module

public import PeriodGeometry.Angles
import SharpLN.AnnularSlice
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The mixed operators in polar coordinates

The source Euler derivative is transferred unchanged, without
division by the radius. The equation thus holds even on the missing
axes of the real box in its holomorphic extension.
-/

set_option autoImplicit false

noncomputable section

open SharpLN.LN Complex

namespace SharpPeriods.Boxes.Angles

variable {n s q : ℕ} (A : Angles n s q)

def row (k : Fin (n+n)) : Fin n := Fin.append id id k

def angular (j : Fin n) : ℂ :=
  if h : j.val < s then I * A.scale ⟨j.val, h⟩ else I

def factor (k : Fin (n+n)) : ℂ := Fin.append (fun _ => 1) A.angular k

theorem factor_bound (k : Fin (n+n)) : ‖A.factor k‖ ≤ 1 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp [factor]
  · simp only [factor, Fin.append_right, angular]
    split <;> simp [A.scale_bound, Real.norm_eq_abs]

private theorem blocks_ne (i j : Fin n) : i.castAdd n ≠ j.natAdd n := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

private theorem point_update (z : Space (n+n)) (k : Fin (n+n)) (t : ℂ) :
    A.point (Function.update z k t) =
      Function.update (A.point z) (row k) (A.point (Function.update z k t) (row k)) := by
  funext j
  by_cases h : j = row k
  · subst j; simp
  have hu : j.castAdd n ≠ k := fun e => h (by rw [← e]; simp [row])
  have hv : j.natAdd n ≠ k := fun e => h (by rw [← e]; simp only [row, Fin.append_right, id_eq])
  rw [Function.update_of_ne h]
  simp only [point, Function.update_of_ne hu, Function.update_of_ne hv]

theorem phase_deriv (i : Fin s) (α : ℝ) (v : ℂ) :
    HasDerivAt (A.phase i α) (A.phase i α v * (I * α * A.scale i)) v :=
  (((hasDerivAt_const_mul (A.scale i : ℂ)).const_add (A.center i : ℂ)).const_mul (I * α)).cexp

def phaseFactor (k : Fin (n+n)) (l : Fin (s+q)) : ℂ :=
  if (A.radial (A.slot l)).natAdd n = k then I * A.freq l * A.scale (A.slot l) else 0

theorem phaseFactor_bound (k : Fin (n+n)) (l : Fin (s+q)) : ‖A.phaseFactor k l‖ ≤ 1 := by
  unfold phaseFactor
  split
  · simp only [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (A.freq_bound l)).trans (A.scale_bound _)
  · simp

theorem phases_mixed (z : Space (n+n)) (k : Fin (n+n)) (l : Fin (s+q)) :
    mixed s (fun w => A.phases w l) z k = A.phaseFactor k l * A.phases z l := by
  by_cases he : (A.radial (A.slot l)).natAdd n = k
  · have hn : ¬ k.val < s := by rw [← he]; have := A.axes; simp only [Fin.val_natAdd]; omega
    simp only [mixed, hn, ↓reduceIte, one_mul, phaseFactor, he, phases, Function.update_self]
    rw [(A.phase_deriv ..).deriv, mul_comm]
  · simp only [mixed, phaseFactor, he, ↓reduceIte, phases, Function.update_of_ne he,
      deriv_const, mul_zero, zero_mul]

private def slope (z : Space (n+n)) (k : Fin (n+n)) : ℂ :=
  Fin.append (fun j : Fin n =>
    if h : j.val < s then A.phase ⟨j.val, h⟩ 1 (z (j.natAdd n)) else 1)
    (fun j => (if j.val < s then A.point z j else 1) * A.angular j) k

private theorem point_deriv (z : Space (n+n)) (k : Fin (n+n)) :
    HasDerivAt (fun t => A.point (Function.update z k t) (row k)) (A.slope z k) (z k) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp only [row, slope, Fin.append_left, id_eq, point, Function.update_self,
      Function.update_of_ne (blocks_ne j j).symm, plane]
    by_cases h : j.val < s
    · simp only [h, ↓reduceDIte]
      exact hasDerivAt_mul_const _
    · simp only [h, ↓reduceDIte]
      exact (hasDerivAt_id' _).add_const _
  · simp only [row, slope, Fin.append_right, id_eq, point, Function.update_self,
      Function.update_of_ne (blocks_ne j j), plane, angular]
    by_cases h : j.val < s
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      simpa only [ofReal_one, mul_one, mul_assoc] using
        (A.phase_deriv ⟨j.val,h⟩ 1 (z (j.natAdd n))).const_mul (z (j.castAdd n))
    · simp only [h, ↓reduceDIte, ↓reduceIte, one_mul]
      exact (hasDerivAt_const_mul I).const_add _

/-- Both halves of the new coordinate list differentiate in direction
`row k`. Only the second half introduces a scalar factor. -/
theorem point_mixed (z : Space (n+n)) (k : Fin (n+n)) (f : Space n → ℂ)
    (hf : DifferentiableAt ℂ f (A.point z)) :
    mixed s (fun w => f (A.point w)) z k = A.factor k * mixed s f (A.point z) (row k) := by
  let g := fun t => A.point (Function.update z k t) (row k)
  have hg : g (z k) = A.point z (row k) := by simp [g]
  have hd := (SharpLN.Annular.coordinate_diff hf (row k)).hasDerivAt
  rw [← hg] at hd
  have he := (hd.comp (z k) (A.point_deriv z k)).deriv
  simp only [Function.comp_def, hg, g, ← point_update] at he
  unfold mixed
  rw [he]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · by_cases h : j.val < s <;>
      simp only [factor, row, slope, Fin.append_left, Fin.val_castAdd, id_eq, h, ↓reduceDIte,
        ↓reduceIte, one_mul, mul_one, point, plane]
    ring
  · have hn : ¬ (j.natAdd n).val < s := by have := A.axes; simp only [Fin.val_natAdd]; omega
    simp only [factor, row, slope, Fin.append_right, id_eq, hn, ↓reduceIte, one_mul]
    ring

end SharpPeriods.Boxes.Angles
