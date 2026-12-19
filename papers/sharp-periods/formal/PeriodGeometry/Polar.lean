module

public import PeriodGeometry.Differential
public import PeriodGeometry.System

@[expose] public section

/-!
# A real period tuple on a product of sectors

Substitute the polar and Cartesian arguments and the split states
in a single step. Each substituted polynomial has degree and
coefficient norm at most two. A mixed rule of degree `d` thus
picks up at most a factor `2^d` in coefficient norm.
-/

set_option autoImplicit false

noncomputable section

open MvPolynomial SharpLN.LN SharpLN.Polynomial

namespace SharpPeriods.Boxes

open Reflection

variable {n m d s q B : ℕ}

def polarLength (m s q : ℕ) := m + (s+q)

def polarLevel (n m s q d B : ℕ) : ℕ :=
  let l := polarLength m s q
  max 8 (max (n+n+(l+l)) (max (2*d) (2*(B*2^d+2*(s+q)))))

namespace Angles

variable (A : Angles n s q) (G : ComplexSystem n m s d B 8)

local notation "N" => n+n
local notation "M" => m+(s+q)
local notation "P" => CPoly (N+(M+M))

def values (z : Space N) : Space M :=
  Fin.append (G.value (A.point z)) (A.phases z)

def pointPoly (m : ℕ) (j : Fin n) : CPoly (N+((m+(s+q))+(m+(s+q)))) :=
  let i := (j.castAdd n).castAdd ((m+(s+q))+(m+(s+q)))
  let k := (j.natAdd n).castAdd ((m+(s+q))+(m+(s+q)))
  if h : j.val < s then X i * state N (((⟨j.val, h⟩ : Fin s).castAdd q).natAdd m)
  else pair i k

def column : Fin (n+m) → P :=
  Fin.append (pointPoly m) (fun i => state N (i.castAdd (s+q)))

theorem column_degree (i : Fin (n+m)) : (column (s := s) (q := q) i).totalDegree ≤ 2 := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · simp only [column, Fin.append_left, pointPoly]
    split
    · refine (totalDegree_mul ..).trans (Nat.add_le_add (show _ ≤ 1 by simp) (pair_degree ..))
    · exact (pair_degree ..).trans (by omega)
  · simp only [column, Fin.append_right]
    exact (pair_degree ..).trans (by omega)

theorem column_norm (i : Fin (n+m)) : norm₁ (column (s := s) (q := q) i) ≤ 2 := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · simp only [column, Fin.append_left, pointPoly]
    split
    · refine (norm₁_mul_le ..).trans ?_
      rw [norm₁_X, one_mul]
      exact pair_norm ..
    · exact pair_norm ..
  · simp only [column, Fin.append_right]
    exact pair_norm ..

theorem column_eval (z : Space N) (i : Fin (n+m)) :
    eval (Fin.append z (split (A.values G) z)) (column i) =
      Fin.append (A.point z) (G.value (A.point z)) i := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · simp only [column, Fin.append_left, pointPoly, point, plane]
    split
    next h =>
      simp only [eval_mul, eval_X, Fin.append_left, eval_state, values, Fin.append_right, phase_first]
      rfl
    next => simp only [pair, eval_add, eval_mul, eval_C, eval_X, Fin.append_left]
  · simp only [column, Fin.append_right, eval_state, values, Fin.append_left]

def rules (i : Fin M) (j : Fin N) : P :=
  Fin.append (fun l => C (A.factor j) * (G.rule l (row j)).eval₂ C column)
    (fun b => C (A.phaseFactor j b) * state N (b.natAdd m)) i

theorem rules_degree (i : Fin M) (j : Fin N) : (A.rules G i j).totalDegree ≤ max (2*d) 1 := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · simp only [rules, Fin.append_left]
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, zero_add]
    have h := degree_subst (G.rule t (row j)) (column (s := s) (q := q)) column_degree
    have := G.degree t (row j)
    omega
  · simp only [rules, Fin.append_right]
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, zero_add]
    exact (pair_degree ..).trans (le_max_right ..)

theorem rules_norm (j : Fin N) : ∑ i, norm₁ (A.rules G i j) ≤ B*(2 : ℝ)^d + 2*(s+q) := by
  have hc (c : ℂ) (h : ‖c‖ ≤ 1) (p : P) : norm₁ (C c * p) ≤ norm₁ p := by
    refine (norm₁_mul_le ..).trans ?_
    rw [norm₁_C]
    exact mul_le_of_le_one_left (norm₁_nonneg _) h
  rw [Fin.sum_univ_add]
  simp only [rules, Fin.append_left, Fin.append_right]
  apply add_le_add
  · exact (Finset.sum_le_sum (fun i _ => hc _ (A.factor_bound j) _)).trans
      (G.subst_norm _ _ column_norm)
  · have h (i : Fin (s+q)) : norm₁ (C (A.phaseFactor j i) * state N (i.natAdd m)) ≤ 2 :=
      (hc _ (A.phaseFactor_bound j i) _).trans (pair_norm ..)
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

theorem values_analytic {z : Space N} (hz : z ∈ polydisc N (3/2)) (i : Fin M) :
    AnalyticAt ℂ (fun w => A.values G w i) z := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · simp only [values, Fin.append_left]
    exact (G.analytic _ (A.point_mem hz) t).comp (A.point_analytic z)
  · simp only [values, Fin.append_right]
    exact A.phases_analytic z t

theorem rules_eval {z : Space N} (hz : z ∈ polydisc N (3/2)) (i : Fin M) (j : Fin N) :
    mixed s (fun w => A.values G w i) z j =
      eval (Fin.append z (split (A.values G) z)) (A.rules G i j) := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · simp only [rules, Fin.append_left, eval_mul, eval_C, eval_substitute (A.column_eval G z)]
    rw [← G.eqn _ (A.point_mem hz)]
    simpa only [values, Fin.append_left] using A.point_mixed z j (fun w => G.value w t)
      (G.analytic _ (A.point_mem hz) t).differentiableAt
  · simp only [rules, Fin.append_right, eval_mul, eval_C, eval_state, values, phases_mixed]

/-- This constructor supplies the actual tuple on the enlarged
polydisc, including its rules and their coefficient bounds. -/
def polarTuple : Tuple N (M+M) s (polarLevel n m s q d B) := by
  let L := polarLevel n m s q d B
  have h8 : 8 ≤ L := by simp only [L, polarLevel, polarLength]; omega
  have hs : s ≤ n+n := by have := A.axes; omega
  have hV : 2*(B*2^d+2*(s+q)) ≤ L := by simp only [L, polarLevel, polarLength]; omega
  have hB : B ≤ L := by
    have := Nat.le_mul_of_pos_right B (show 0 < 2^d by positivity)
    omega
  change Tuple N (M+M) s L
  refine tuple (R := 3/2) (A.values G) (A.rules G)
    (by simp only [L, polarLevel, polarLength]; omega) (by simp only [L, polarLevel, polarLength]; omega)
    hs (by omega) (by norm_num) (by norm_num; exact_mod_cast (show 2 ≤ L by omega))
    (fun _ hz => A.values_analytic G hz) ?_ ?_ ?_ (fun _ hz => A.rules_eval G hz)
  · intro z hz i
    refine Fin.addCases (fun t => ?_) (fun t => ?_) i
    · simp only [values, Fin.append_left]
      exact (G.bound _ (A.point_mem hz) t).trans (Nat.cast_le.mpr hB)
    · simp only [values, Fin.append_right]
      exact (A.phases_bound hz t).le.trans (by exact_mod_cast h8)
  · intro i j
    exact (A.rules_degree G i j).trans (by simp only [L, polarLevel, polarLength]; omega)
  · intro j
    exact (mul_le_mul_of_nonneg_left (A.rules_norm G j) (by norm_num)).trans (by exact_mod_cast hV)

theorem polarTuple_value : (A.polarTuple G).value = split (A.values G) := rfl

/-- Recover a complex entry from the real tuple on the sector. -/
theorem recover (x : RealSpace N) (i : Fin M) :
    ((A.polarTuple G).value (liftReal x) (i.castAdd M)).re +
      Complex.I * ((A.polarTuple G).value (liftReal x) (i.natAdd M)).re =
    A.values G (liftReal x) i := by
  rw [polarTuple_value, split_re, split_im, mul_comm]
  exact Complex.re_add_im _

end Angles

end SharpPeriods.Boxes
