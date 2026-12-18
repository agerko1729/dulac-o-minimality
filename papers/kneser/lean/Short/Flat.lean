import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-! Polynomial bounds and superpolynomial smallness in an ordered field.
At an infinite hyperreal scale x these express the bounds on sequences
in sections 7–8 of the proof. -/

noncomputable section
namespace Short.Flat

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {x y v w : K}

def Mod (x v : K) : Prop := ∃ n : ℕ, |v| ≤ x^n
def Negl (x v : K) : Prop := ∀ n : ℕ, |v| * x^n ≤ 1

theorem Mod.of_le_one (h : |v| ≤ 1) : Mod x v := ⟨0, by simpa using h⟩
theorem Mod.zero (x : K) : Mod x 0 := of_le_one (by simp)
theorem Mod.one (x : K) : Mod x 1 := of_le_one (by simp)
theorem Mod.self (hx : 2 ≤ x) : Mod x x := ⟨1, by rw [pow_one, abs_of_nonneg (by linarith)]⟩

theorem Mod.mono (h : Mod x v) (hx : 2 ≤ x) (hxy : x ≤ y) : Mod y v := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hn.trans (pow_le_pow_left₀ (by linarith) hxy n)⟩

theorem Mod.neg (hv : Mod x v) : Mod x (-v) := by simpa only [Mod, abs_neg] using hv

theorem Mod.add (hv : Mod x v) (hw : Mod x w) (hx : 2 ≤ x) : Mod x (v+w) := by
  obtain ⟨n, hn⟩ := hv
  obtain ⟨m, hm⟩ := hw
  have h1 : 1 ≤ x := by linarith
  refine ⟨max n m + 1, ?_⟩
  calc
    |v+w| ≤ |v| + |w| := abs_add_le _ _
    _ ≤ x^(max n m) + x^(max n m) :=
      add_le_add (hn.trans (pow_le_pow_right₀ h1 (le_max_left _ _)))
        (hm.trans (pow_le_pow_right₀ h1 (le_max_right _ _)))
    _ = x^(max n m) * 2 := (mul_two _).symm
    _ ≤ x^(max n m+1) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left hx (pow_nonneg (by linarith) _)

theorem Mod.sub (hv : Mod x v) (hw : Mod x w) (hx : 2 ≤ x) : Mod x (v-w) := by
  rw [sub_eq_add_neg]; exact hv.add hw.neg hx

theorem Mod.mul (hv : Mod x v) (hw : Mod x w) (hx : 2 ≤ x) : Mod x (v*w) := by
  obtain ⟨n, hn⟩ := hv
  obtain ⟨m, hm⟩ := hw
  refine ⟨n+m, ?_⟩
  rw [abs_mul, pow_add]
  exact mul_le_mul hn hm (abs_nonneg _) (pow_nonneg (by linarith) _)

theorem Mod.pow (hv : Mod x v) (n : ℕ) (hx : 2 ≤ x) : Mod x (v^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Mod.one x
  | succ n ih => rw [pow_succ]; exact ih.mul hv hx

theorem Negl.zero (x : K) : Negl x 0 := by intro n; simp
theorem Negl.mod (hv : Negl x v) : Mod x v := Mod.of_le_one (by simpa using hv 0)
theorem Negl.neg (hv : Negl x v) : Negl x (-v) := by simpa only [Negl, abs_neg] using hv

theorem Negl.mono (hv : Negl x v) (hy : 2 ≤ y) (hyx : y ≤ x) : Negl y v := by
  intro n
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hyx n)
    (abs_nonneg v)).trans (hv n)

theorem Negl.of_le (hv : Negl x v) (hw : |w| ≤ |v|) (hx : 2 ≤ x) : Negl x w := by
  intro n
  exact (mul_le_mul_of_nonneg_right hw (pow_nonneg (by linarith) n)).trans (hv n)

theorem Negl.add (hv : Negl x v) (hw : Negl x w) (hx : 2 ≤ x) : Negl x (v+w) := by
  intro n
  have h0 : 0 ≤ x := by linarith
  have ha : |v+w| * x^n * 2 ≤ 1 + 1 := calc
    _ ≤ |v+w| * x^n * x :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg (abs_nonneg _) (pow_nonneg h0 n))
    _ = |v+w| * x^(n+1) := by rw [pow_succ, mul_assoc]
    _ ≤ (|v| + |w|) * x^(n+1) :=
      mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg h0 _)
    _ ≤ 1 + 1 := by rw [add_mul]; exact add_le_add (hv _) (hw _)
  linarith

theorem Negl.sub (hv : Negl x v) (hw : Negl x w) (hx : 2 ≤ x) : Negl x (v-w) := by
  rw [sub_eq_add_neg]; exact hv.add hw.neg hx

theorem Negl.mul_mod (hv : Negl x v) (hw : Mod x w) (hx : 2 ≤ x) : Negl x (v*w) := by
  obtain ⟨m, hm⟩ := hw
  intro n
  rw [abs_mul]
  calc
    _ ≤ |v| * x^m * x^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
        (pow_nonneg (by linarith) _)
    _ = |v| * x^(m+n) := by rw [pow_add, mul_assoc]
    _ ≤ 1 := hv _

theorem Mod.mul_negl (hv : Mod x v) (hw : Negl x w) (hx : 2 ≤ x) : Negl x (v*w) := by
  rw [mul_comm]; exact hw.mul_mod hv hx

variable {B σ : Type*} [CommRing B]

def ideal (x : K) (hx : 2 ≤ x) (φ : B →+* K) (hφ : ∀ b, Mod x (φ b)) : Ideal B where
  carrier := {b | Negl x (φ b)}
  zero_mem' := by change Negl x (φ 0); rw [map_zero]; exact Negl.zero x
  add_mem' := by
    intro a b ha hb
    change Negl x (φ (a+b))
    rw [map_add]
    exact Negl.add ha hb hx
  smul_mem' := by
    intro a b hb
    change Negl x (φ (a*b))
    rw [map_mul]
    exact (hφ a).mul_negl hb hx

theorem eval_moderate (hx : 2 ≤ x) (φ : B →+* K) (hφ : ∀ b, Mod x (φ b))
    (z : σ → K) (hz : ∀ i, Mod x (z i)) (p : MvPolynomial σ B) :
    Mod x (MvPolynomial.eval₂Hom φ z p) := by
  induction p using MvPolynomial.induction_on with
  | C b => simpa using hφ b
  | add a b ha hb => rw [map_add]; exact ha.add hb hx
  | mul_X a i ha => rw [map_mul]; exact ha.mul (by simpa using hz i) hx

end Short.Flat
