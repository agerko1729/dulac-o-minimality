module

public import SharpLN.PolyMinima
public import SharpLN.LevelPersistence
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A component bound for one equation and one strict inequality

For a finite sample in distinct components of `P = 0, Q > 0`, cut
off `Q` by multiplication by `R - ∑ i, x i ^ 2`. Every sample forces
a local minimum of the polynomial obtained by subtracting `t` times
that product from `P` and adding a higher-degree perturbation of size
`t ^ 2`. Only `R` and `t` depend on the sample, not the powers.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Minima

open MvPolynomial Set Filter
open scoped Topology

noncomputable section

variable {m : ℕ}

private def rho (x : Fin m → ℝ) := ∑ i, x i ^ 2

private theorem rho_nonneg (x : Fin m → ℝ) : 0 ≤ rho x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private theorem rho_cont : Continuous (rho (m := m)) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)

private theorem compact_rho (R : ℝ) : IsCompact {x : Fin m → ℝ | rho x ≤ R} := by
  have sub : {x : Fin m → ℝ | rho x ≤ R} ⊆ Icc (fun _ => -(R+1)) (fun _ => R+1) := by
    intro x hx
    have h (i : Fin m) : x i ^ 2 ≤ R :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans hx
    constructor <;> intro i
    · dsimp
      nlinarith [h i, sq_nonneg (x i + 1)]
    · dsimp
      nlinarith [h i, sq_nonneg (x i - 1)]
  exact isCompact_Icc.of_isClosed_subset (isClosed_le rho_cont continuous_const) sub

private def cap (R : ℝ) : MvPolynomial (Fin m) ℝ := C R - ∑ i, X i ^ 2

private theorem eval_cap (R : ℝ) (x : Fin m → ℝ) : eval x (cap R) = R - rho x := by
  simp [cap, rho]

private theorem cap_degree (R : ℝ) : (cap (m := m) R).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_pow _ 2).trans (by simp)

private theorem tilt_degree {D : ℕ} (P Q : MvPolynomial (Fin m) ℝ)
    (hp : P.totalDegree ≤ D) (hq : Q.totalDegree ≤ D) (R t : ℝ) :
    (P - C t * (Q * cap R)).totalDegree < D+3 := by
  have h₁ := (totalDegree_mul Q (cap R)).trans (Nat.add_le_add hq (cap_degree R))
  have h₂ := totalDegree_mul (C t) (Q * cap R)
  rw [totalDegree_C, zero_add] at h₂
  exact lt_of_le_of_lt (totalDegree_sub _ _) (max_lt (by omega) (by omega))

theorem level_bound {D : ℕ} (P Q : MvPolynomial (Fin m) ℝ)
    (hp : P.totalDegree ≤ D) (hq : Q.totalDegree ≤ D) (hn : ∀ x, 0 ≤ eval x P) :
    ENat.card (ConnectedComponents {x : Fin m → ℝ | eval x P = 0 ∧ 0 < eval x Q}) ≤
      (↑((D+3)^m) : ℕ∞) := by
  classical
  let S := {x : Fin m → ℝ | eval x P = 0 ∧ 0 < eval x Q}
  apply ENat.forall_natCast_le_iff_le.mp
  intro k hk
  change (k : ℕ∞) ≤ ENat.card (ConnectedComponents S) at hk
  rw [← encard_univ] at hk
  obtain ⟨a, _, ha⟩ := (le_encard_iff_exists_fin_injective _ k).mp hk
  choose x hx using fun i => ConnectedComponents.surjective_coe (a i)
  have hi : Function.Injective (fun i => ConnectedComponents.mk (x i)) := by
    intro i j he
    exact ha ((hx i).symm.trans (he.trans (hx j)))
  let R := (∑ i, rho (x i).val) + 1
  have hr (i : Fin k) : rho (x i).val < R :=
    (Finset.single_le_sum (fun j _ => rho_nonneg (x j).val) (Finset.mem_univ i)).trans_lt
      (lt_add_one _)
  let h (t : ℝ) (y : Fin m → ℝ) := eval y (Q * cap R) - t * ∑ i, y i ^ (D+3+1)
  have hh : Continuous (Function.uncurry h) := by
    exact ((eval_cont _).comp continuous_snd).sub (continuous_fst.mul
      (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).pow _))
  have hh₀ (y : Fin m → ℝ) : h 0 y = eval y Q * (R - rho y) := by
    simp only [h, zero_mul, sub_zero, eval_mul, eval_cap]
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (k : ℕ∞) ≤ {y | IsLocalMin (tilted (fun y => eval y P) h t) y}.encard := by
    apply level_sample (compact_rho R) (eval_cont P) hn hh x hi
    · intro i
      refine ⟨(hr i).le, (x i).prop.1, ?_⟩
      rw [hh₀]
      exact mul_pos (x i).prop.2 (sub_pos.mpr (hr i))
    · intro y hy h₀ hpos
      rw [hh₀] at hpos
      have hg := pos_of_mul_pos_left hpos (sub_nonneg.mpr hy)
      have hy' : rho y < R := sub_pos.mp (pos_of_mul_pos_right hpos hg.le)
      refine ⟨⟨h₀, hg⟩, ?_⟩
      exact interior_maximal (fun _ hz => le_of_lt hz)
        (isOpen_lt rho_cont continuous_const) hy'
  obtain ⟨t, ht, hc⟩ := (eventually_mem_nhdsWithin.and hnear).exists
  have he : tilted (fun y => eval y P) h t =
      perturb (P - C t * (Q * cap R)) (D+3) (t^2) := by
    funext y
    simp only [tilted, h, perturb, eval_sub, eval_mul, eval_C]
    ring
  rw [he] at hc
  exact hc.trans (perturbed_count _ (tilt_degree P Q hp hq R t) (pow_pos ht 2))

theorem level_components {D : ℕ} (P Q : MvPolynomial (Fin m) ℝ)
    (hp : P.totalDegree ≤ D) (hq : Q.totalDegree ≤ D) (hn : ∀ x, 0 ≤ eval x P) :
    ENat.card (ConnectedComponents {x : Fin m → ℝ | eval x P = 0 ∧ 0 < eval x Q}) ≤
      (↑((D+2*m+2)^m) : ℕ∞) := by
  refine (level_bound P Q hp hq hn).trans (Nat.cast_le.mpr ?_)
  by_cases hm : m = 0
  · simp [hm]
  · exact Nat.pow_le_pow_left (by omega) _

end
end SharpLN.Minima
