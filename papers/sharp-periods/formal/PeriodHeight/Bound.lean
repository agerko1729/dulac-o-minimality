module

public import PeriodFlat.Matrix
public import SharpLN.PolynomialNorm

@[expose] public section

/-!
# Integer polynomials and a bound on the sum of absolute coefficients

All polynomials in the differential equations use ordinary real
coefficients. Membership in the image of integer polynomials
certifies arithmetic integrality.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial SharpLN.Polynomial

variable {n : ℕ}

def integralRing (n : ℕ) : Subring (Poly n) := (MvPolynomial.map (Int.castRingHom ℝ)).range

def mass (p : Poly n) := norm₁ (MvPolynomial.map Complex.ofRealHom p)

theorem mass_eq (p : Poly n) : mass p = ∑ a ∈ p.support, |p.coeff a| := by
  unfold mass norm₁
  rw [support_map_of_injective _ Complex.ofRealHom.injective]
  simp [coeff_map, Real.norm_eq_abs]

structure Bound (p : Poly n) (B : ℕ) : Prop where
  int : p ∈ integralRing n
  le : mass p ≤ B

namespace Bound

variable {p q : Poly n} {a b : ℕ}

theorem mono (h : Bound p a) (he : a ≤ b) : Bound p b :=
  ⟨h.int, h.le.trans (Nat.cast_le.mpr he)⟩

theorem zero (b : ℕ) : Bound (0 : Poly n) b :=
  ⟨(integralRing n).zero_mem, by simp [mass]⟩

theorem one : Bound (1 : Poly n) 1 :=
  ⟨(integralRing n).one_mem, by simp [mass]⟩

theorem coord (i : Fin n) : Bound (X i) 1 := by
  exact ⟨⟨X i, by simp⟩, by simp [mass]⟩

theorem num (a : ℕ) : Bound (C (a : ℝ) : Poly n) a := by
  exact ⟨⟨C (a : ℤ), by simp⟩, by simp [mass, -map_natCast]⟩

theorem add (h : Bound p a) (g : Bound q b) : Bound (p+q) (a+b) := by
  refine ⟨(integralRing n).add_mem h.int g.int, ?_⟩
  rw [Nat.cast_add, mass, map_add]
  exact (norm₁_add_le ..).trans (add_le_add h.le g.le)

theorem neg (h : Bound p a) : Bound (-p) a := by
  refine ⟨(integralRing n).neg_mem h.int, ?_⟩
  simpa only [mass_eq, support_neg, coeff_neg, abs_neg] using h.le

theorem sub (h : Bound p a) (g : Bound q b) : Bound (p-q) (a+b) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul (h : Bound p a) (g : Bound q b) : Bound (p*q) (a*b) := by
  refine ⟨(integralRing n).mul_mem h.int g.int, ?_⟩
  rw [Nat.cast_mul, mass, map_mul]
  exact (norm₁_mul_le ..).trans (mul_le_mul h.le g.le (norm₁_nonneg _) (Nat.cast_nonneg _))

theorem coefficient (h : Bound p a) (e : Fin n →₀ ℕ) :
    ∃ z : ℤ, p.coeff e = (z : ℝ) ∧ z.natAbs ≤ a := by
  obtain ⟨f, hf⟩ := h.int
  have he : p.coeff e = (f.coeff e : ℤ) := by rw [← hf, coeff_map]; rfl
  refine ⟨f.coeff e, he, ?_⟩
  have ha : |p.coeff e| ≤ mass p := by
    by_cases hp : e ∈ p.support
    · rw [mass_eq]; exact Finset.single_le_sum (f := fun d => |p.coeff d|) (fun _ _ => abs_nonneg _) hp
    · rw [notMem_support_iff.mp hp, abs_zero]; exact norm₁_nonneg _
  have hh := ha.trans h.le
  rw [he, ← Int.cast_abs, ← Int.natCast_natAbs] at hh
  exact_mod_cast hh

end Bound

end SharpPeriods.Height
