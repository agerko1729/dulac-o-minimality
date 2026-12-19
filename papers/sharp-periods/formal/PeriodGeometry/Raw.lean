module

public import PeriodGeometry.Selection

@[expose] public section

/-!
# Charging a holomorphic polynomial chain

Keep the ordinary rules as polynomials and calculate the
mixed degree and coefficient costs from those polynomials.
Only a bound on the chosen values is needed separately.
-/

noncomputable section

set_option autoImplicit false

open Set SharpLN.LN SharpLN.Polynomial SharpPeriods.Horizontal
open SharpPeriods.Boxes MvPolynomial

namespace SharpPeriods.AlgebraicChart

variable {n m s : ℕ} {U : Set (Space n)} {R : ℝ}

structure Chain (n m : ℕ) (U : Set (Space n)) where
  value : Space n → Space m
  analytic : AnalyticOnNhd ℂ value U
  rule : Fin m → Fin n → CPoly (n+m)
  eqn : ∀ z ∈ U, ∀ i j,
    direction j (fun w => value w i) z = eval (Fin.append z (value z)) (rule i j)

namespace Chain

variable (C : Chain n m U)

theorem entry (i : Fin m) {x : Space n} (hx : x ∈ U) :
    AnalyticAt ℂ (fun y => C.value y i) x := (Horizontal.proj_analytic i _).comp (C.analytic _ hx)

def ruleMix (s : ℕ) (i : Fin m) (j : Fin n) : CPoly (n+m) :=
  (if j.val < s then X (j.castAdd m) else 1) * C.rule i j

def degree (s : ℕ) := Finset.univ.sup fun i => Finset.univ.sup fun j => (C.ruleMix s i j).totalDegree

def weight (s : ℕ) := Finset.univ.sup fun j => ⌈∑ i, norm₁ (C.ruleMix s i j)⌉₊

theorem degree_le (i : Fin m) (j : Fin n) : (C.ruleMix s i j).totalDegree ≤ C.degree s :=
  (Finset.le_sup (f := fun j => (C.ruleMix s i j).totalDegree) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun i => Finset.univ.sup (fun j => (C.ruleMix s i j).totalDegree)) (Finset.mem_univ i))

theorem weight_le (j : Fin n) : ∑ i, norm₁ (C.ruleMix s i j) ≤ C.weight s :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (Finset.le_sup (f := fun j => ⌈∑ i, norm₁ (C.ruleMix s i j)⌉₊) (Finset.mem_univ j)))

theorem eval_mix (s : ℕ) {x : Space n} (hx : x ∈ U) (i : Fin m) (j : Fin n) :
    mixed s (fun w => C.value w i) x j = eval (Fin.append x (C.value x)) (C.ruleMix s i j) := by
  rw [mixed_direction (C.entry i hx).differentiableAt,C.eqn x hx,ruleMix,map_mul]
  unfold multiplier
  split <;> simp

def system (hs : s ≤ n) (hu : polydisc n R ⊆ U) (B : ℕ)
    (hB : ∀ x ∈ polydisc n R, ∀ i, ‖C.value x i‖ ≤ B) :
    ComplexSystem n m s (C.degree s) (max B (C.weight s)) R where
  euler := hs
  value := C.value
  analytic _ hx i := C.entry i (hu hx)
  bound x hx i := (hB x hx i).trans (Nat.cast_le.mpr (le_max_left _ _))
  rule := C.ruleMix s
  degree i j := C.degree_le i j
  norm j := (C.weight_le j).trans (Nat.cast_le.mpr (le_max_right _ _))
  eqn _ hx i j := C.eval_mix s (hu hx) i j

theorem exists_system (hs : s ≤ n) (hu : Metric.closedBall (0 : Space n) R ⊆ U) (hR : 0 < R) :
    ∃ B, ∃ H : ComplexSystem n m s (C.degree s) B R, H.value = C.value := by
  have sub : polydisc n R ⊆ Metric.closedBall (0 : Space n) R := by
    intro x hx
    rw [Metric.mem_closedBall,dist_pi_le_iff hR.le]
    exact fun i => by simpa using (hx i).le
  have hc (i : Fin m) : ContinuousOn (fun y => C.value y i) (Metric.closedBall 0 R) :=
    fun x hx => (C.entry i (hu hx)).continuousAt.continuousWithinAt
  obtain ⟨B,_,hb⟩ := compact_bound (isCompact_closedBall _ _) hc
  exact ⟨_,C.system hs (sub.trans hu) ⌈B⌉₊ (fun x hx i => (hb x (sub hx) i).trans (Nat.le_ceil _)),rfl⟩

end Chain

end SharpPeriods.AlgebraicChart