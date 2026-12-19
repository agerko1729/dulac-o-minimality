module

public import PeriodRoots.Separation
public import PeriodRoots.One
public import PeriodRoots.State
public import PeriodTransport.Volume
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# Recovering lower-degree integrals by Lagrange interpolation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset MvPolynomial SharpPeriods.Horizontal

variable {r : ℕ} (z : Space r) (i j : Fin r)

def gap := atPoint (z i) (basis z i)

theorem gap_eq : gap z i = ∏ j ∈ univ.erase i, (z i-z j) := at_factors ..

theorem gap_ne (h : Function.Injective z) : gap z i ≠ 0 := by
  rw [gap_eq]
  exact prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr (h.ne (mem_erase.mp hk).1.symm)

theorem off_zero (h : i ≠ j) : atPoint (z i) (basis z j) = 0 :=
  has_root i (mem_erase.mpr ⟨h,mem_univ _⟩)

def interpolant (p : CP 1) :=
  ∑ i, C (atPoint (z i) p / gap z i) * basis z i

theorem interpolant_degree (p : CP 1) : (interpolant z p).totalDegree ≤ r-1 := by
  refine totalDegree_finsetSum_le fun k _ => (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  exact basis_degree z k

theorem interpolant_value (p : CP 1) (h : Function.Injective z) :
    atPoint (z i) (interpolant z p) = atPoint (z i) p := by
  simp only [interpolant,map_sum,map_mul,at_const]
  rw [sum_eq_single i]
  · exact div_mul_cancel₀ _ (gap_ne z i h)
  · exact fun j _ hj => by rw [off_zero z i j hj.symm,mul_zero]
  · simp

theorem interpolation (p : CP 1) (h : Function.Injective z) (hd : p.totalDegree < r) :
    interpolant z p = p := by
  refine line.injective (Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ h (fun i => ?_) ?_)
  · rw [line_eval,line_eval]
    exact interpolant_value z i p h
  · rw [Fintype.card_fin,max_lt_iff]
    exact ⟨((line_degree _).trans (interpolant_degree z p)).trans_lt (by omega),
      (line_degree p).trans_lt hd⟩

theorem reconstruction {d q : ℕ} (s : Connection.Coeffs 1 d q) (p : CP 1)
    (h : Function.Injective z) (hd : p.totalDegree < r) :
    (∑ i, atPoint (z i) p / gap z i * state s z i) = mu s p := by
  conv_rhs => rw [← interpolation z p h hd]
  simp only [interpolant,map_sum,← smul_eq_C_mul,map_smul,smul_eq_mul,state]

theorem approximation_output {d l : ℕ} (s : Volumes.Arrangement 1 d l) (hs : good s)
    (ha : s ∈ Volumes.admissible 1 d l) (h : Function.Injective z) (hd : (l+1)*d < r) :
    (∑ i, atPoint (z i) (up 1 (Transport.volumePoly s)) / gap z i * state s z i) =
      (Volumes.approximation s : ℂ) := by
  rw [reconstruction z _ _ h ((up_degree _).trans_lt ((Transport.volumePoly_degree s).trans_lt hd)),
    mu,lift_up,evaluated hs,Transport.volume_moment ha]

end SharpPeriods.Roots
