module

public import SharpLN.OrdinarySeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exponentiating a small polynomial derivation

The factorial denominator compensates for the linear growth
of the degree under iteration. The resulting estimates hold
jointly in all variables, including any velocity parameters.
-/

namespace SharpLN.Ordinary

open MvPolynomial PathPolynomial
open scoped ContDiff

noncomputable section

set_option autoImplicit false

variable {σ : Type*} [Fintype σ] (V : σ → MvPolynomial σ ℝ) (p : MvPolynomial σ ℝ)

def lie : ℕ → MvPolynomial σ ℝ
  | 0 => p
  | n+1 => C ((n+1 : ℝ)⁻¹) * diff V (lie n)

def flow := series (lie V p)

variable {D : ℕ} {M R : ℝ}

theorem lie_degree (hd : ∀ i, (V i).totalDegree ≤ D) (hp : p.totalDegree ≤ D) (n : ℕ) :
    (lie V p n).totalDegree ≤ (n+1) * D := by
  induction n with
  | zero => simpa [lie] using hp
  | succ n ih =>
    rw [lie]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Nat.succ_mul]
    exact (diff_degree _ _ hd _).trans (Nat.add_le_add_right ih D)

theorem lie_norm (hd : ∀ i, (V i).totalDegree ≤ D) (hp : p.totalDegree ≤ D)
    (hM : 0 ≤ M) (hv : ∀ i, realNorm (V i) ≤ M) (n : ℕ) :
    realNorm (lie V p n) ≤ realNorm p * (Fintype.card σ * D * M)^n := by
  have hpos := realNorm_nonneg p
  induction n with
  | zero => simp [lie]
  | succ n ih =>
    let q := lie V p n
    have hd' : (q.totalDegree : ℝ) ≤ (n+1 : ℝ) * D := by exact_mod_cast lie_degree V p hd hp n
    have hn : 0 < (n+1 : ℝ) := by positivity
    rw [lie]
    refine (realNorm_mul _ _).trans ?_
    rw [realNorm_C, abs_of_pos (inv_pos.mpr hn)]
    apply (inv_mul_le_iff₀ hn).mpr
    refine (realNorm_diff q V hv).trans ?_
    calc
      _ ≤ Fintype.card σ * (((n+1 : ℝ) * D) * (realNorm p * (Fintype.card σ * D * M)^n) * M) := by
        have := realNorm_nonneg q
        gcongr
      _ = _ := by rw [pow_succ]; ring

def scale (σ : Type*) [Fintype σ] (D : ℕ) (M R : ℝ) := Fintype.card σ * D * M * R^D

theorem lie_moment (hd : ∀ i, (V i).totalDegree ≤ D) (hp : p.totalDegree ≤ D)
    (hM : 0 ≤ M) (hv : ∀ i, realNorm (V i) ≤ M) (hr : 1 ≤ R) (k n : ℕ) :
    moment R k (lie V p n) ≤
      (D : ℝ)^k * realNorm p * R^D * ((n+1 : ℝ)^k * scale σ D M R ^ n) := by
  have h := lie_degree V p hd hp n
  have h' : ((lie V p n).totalDegree : ℝ) ≤ (n+1 : ℝ)*D := by exact_mod_cast h
  have hl := lie_norm V p hd hp hM hv n
  have hn := realNorm_nonneg (lie V p n)
  have hq := realNorm_nonneg p
  unfold moment
  calc
    _ ≤ ((n+1 : ℝ)*D)^k * (realNorm p * (Fintype.card σ * D * M)^n) * R^((n+1)*D) := by gcongr
    _ = _ := by rw [mul_comm (n+1 : ℕ), pow_mul, pow_succ, scale, mul_pow]; ring

private theorem moments_sum {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < 1) (k : ℕ) :
    Summable (fun n : ℕ => (n+1 : ℝ)^k * t^n) := by
  by_cases ht : t = 0
  · subst t
    apply (summable_nat_add_iff 1).mp
    simp
  have h := summable_pow_mul_geometric_of_norm_lt_one k (show ‖t‖ < 1 by simpa [abs_of_nonneg h₀])
  have hu := ((summable_nat_add_iff 1).mpr h).mul_right t⁻¹
  simpa only [Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc, mul_inv_cancel₀ ht, mul_one] using hu

theorem lie_converges (hd : ∀ i, (V i).totalDegree ≤ D) (hp : p.totalDegree ≤ D)
    (hM : 0 ≤ M) (hv : ∀ i, realNorm (V i) ≤ M) (hr : 1 ≤ R) (ht : scale σ D M R < 1) :
    Converges (lie V p) R := by
  intro k
  have hs : 0 ≤ scale σ D M R := by unfold scale; positivity
  exact Summable.of_nonneg_of_le (fun _ => moment_nonneg (by positivity) _ _)
    (lie_moment V p hd hp hM hv hr k) ((moments_sum hs ht k).mul_left _)

theorem flow_smooth (hd : ∀ i, (V i).totalDegree ≤ D) (hp : p.totalDegree ≤ D)
    (hM : 0 ≤ M) (hv : ∀ i, realNorm (V i) ≤ M) (hr : 1 ≤ R) (ht : scale σ D M R < 1)
    {x : σ → ℝ} (hx : ‖x‖ < R) : ContDiffAt ℝ ∞ (flow V p) x :=
  (lie_converges V p hd hp hM hv hr ht).contDiffAt hr hx

end
end SharpLN.Ordinary
