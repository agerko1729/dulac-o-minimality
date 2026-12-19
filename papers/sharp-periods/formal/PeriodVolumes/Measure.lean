module

public import SharpLN.LogNoetherian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Recovering an improper volume from bounded volumes

The unit ball is defined by the sum of the squared coordinates.
Its dilates exhaust the space, including the zero-dimensional case.
Finiteness and the finite value are equivalent to a least-upper-bound
condition using positive real radii.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory
open scoped Pointwise

variable {m : ℕ} {r a : ℝ}

def square (x : RealSpace m) := ∑ i, (x i)^2

def unit (m : ℕ) := {x : RealSpace m | square x < 1}

theorem square_nonneg (x : RealSpace m) : 0 ≤ square x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem square_smul (r : ℝ) (x : RealSpace m) : square (r • x) = r^2 * square x := by
  simp only [square, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem square_cont (m : ℕ) : Continuous (square (m := m)) := by
  unfold square
  fun_prop

theorem measurable_unit (m : ℕ) : MeasurableSet (unit m) :=
  (isOpen_lt (square_cont m) continuous_const).measurableSet

theorem unit_box (m : ℕ) : unit m ⊆ Icc (-1) 1 := by
  intro x hx
  have hi (i : Fin m) : (x i)^2 < 1 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans_lt hx
  constructor
  · intro i; change -1 ≤ x i; nlinarith [hi i]
  · intro i; change x i ≤ 1; nlinarith [hi i]

theorem finite_unit (m : ℕ) : volume (unit m) < ⊤ :=
  lt_of_le_of_lt (measure_mono (unit_box m)) isCompact_Icc.measure_lt_top

def scaled (S : Set (RealSpace m)) (r : ℝ) := unit m ∩ (r • ·) ⁻¹' S

def within (S : Set (RealSpace m)) (r : ℝ) := {x ∈ S | square x < r^2}

theorem dilate (S : Set (RealSpace m)) (hr : 0 < r) : r • scaled S r = within S r := by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hs⟩,rfl⟩
    refine ⟨hs,?_⟩
    rw [square_smul]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hy (sq_pos_of_pos hr)
  · rintro ⟨hx,hs⟩
    let y := r⁻¹ • x
    have he : r • y = x := smul_inv_smul₀ hr.ne' x
    refine ⟨y,⟨?_,show r • y ∈ S by rwa [he]⟩,he⟩
    rw [← he, square_smul] at hs
    exact lt_of_mul_lt_mul_left (show r^2 * square y < r^2 * 1 by simpa using hs) (sq_nonneg r)

theorem within_volume (S : Set (RealSpace m)) (hr : 0 < r) :
    volume (within S r) = ENNReal.ofReal (r^m * (volume (scaled S r)).toReal) := by
  have hs : volume (scaled S r) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_left) (finite_unit m)).ne
  rw [← dilate S hr, Measure.addHaar_smul_of_nonneg _ hr.le, ENNReal.ofReal_mul (pow_nonneg hr.le _),
    ENNReal.ofReal_toReal hs]
  simp only [RealSpace, Module.finrank_pi, Fintype.card_fin]

theorem exhaust (S : Set (RealSpace m)) :
    volume S = ⨆ n : ℕ, volume (within S (n+1)) := by
  let W (n : ℕ) := within S (n+1)
  have hm : Monotone W := by
    intro i j hij x hx
    have hi : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    exact ⟨hx.1,hx.2.trans_le (pow_le_pow_left₀ (by positivity) (by linarith) _)⟩
  have he : ⋃ n, W n = S := by
    ext x
    constructor
    · rintro hx; obtain ⟨i,hi⟩ := mem_iUnion.mp hx; exact hi.1
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_gt (square x)
      refine mem_iUnion_of_mem n ⟨hx,?_⟩
      nlinarith [square_nonneg x]
  have hv : volume (⋃ n, W n) = ⨆ n, volume (W n) := hm.measure_iUnion
  rw [he] at hv
  exact hv

def Upper (S : Set (RealSpace m)) (a : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r^m * (volume (scaled S r)).toReal ≤ a

theorem upper_iff (S : Set (RealSpace m)) (a : ℝ) :
    Upper S a ↔ volume S ≠ ⊤ ∧ (volume S).toReal ≤ a := by
  constructor
  · intro h
    have ha : 0 ≤ a := (mul_nonneg (by positivity) ENNReal.toReal_nonneg).trans (h 1 one_pos)
    have hy : volume S ≤ ENNReal.ofReal a := by
      rw [exhaust S]
      refine iSup_le fun n => ?_
      rw [within_volume S (by positivity)]
      exact ENNReal.ofReal_le_ofReal (h _ (by positivity))
    exact ⟨(hy.trans_lt ENNReal.ofReal_lt_top).ne, ENNReal.toReal_le_of_le_ofReal ha hy⟩
  · rintro ⟨hs,ha⟩ r hr
    apply (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg.trans ha)).mp
    rw [← within_volume S hr]
    exact (measure_mono (show within S r ⊆ S from fun _ hx => hx.1)).trans
      ((ENNReal.le_ofReal_iff_toReal_le hs (ENNReal.toReal_nonneg.trans ha)).mpr ha)

theorem least_iff (S : Set (RealSpace m)) (a : ℝ) :
    (Upper S a ∧ ∀ b, Upper S b → a ≤ b) ↔ volume S ≠ ⊤ ∧ a = (volume S).toReal := by
  simp_rw [upper_iff]
  constructor
  · rintro ⟨⟨hs,ha⟩,hh⟩
    exact ⟨hs,le_antisymm (hh _ ⟨hs,le_rfl⟩) ha⟩
  · rintro ⟨hs,rfl⟩
    exact ⟨⟨hs,le_rfl⟩,fun _ h => h.2⟩

end SharpPeriods.Volumes
