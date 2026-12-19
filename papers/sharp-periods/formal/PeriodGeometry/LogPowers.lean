module

public import PeriodGeometry.Cost
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Logarithms and real powers in the period filtration

On every positive axis record its logarithm once. Each power may
use a different real exponent and any of the positive axes. Its
equation costs three independently of the exponent. All these extra
coordinates are existentially quantified in the chart image.
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpLN.LN SharpLN.Filtration SharpLN.Formula

namespace SharpPeriods.Boxes

variable {n m s k q v F D d : ℕ} {ι : Type*}

private theorem exp_cost (i j : Fin n) (c : ℝ) :
    Psi n {x | x j = Real.exp (x i * c)} (n+2) 3 := by
  let p : Fin 2 → RPoly n := ![X i * C c, X j]
  have hd : ∀ a, (p a).totalDegree ≤ 1 := by
    intro a
    fin_cases a
    · exact (totalDegree_mul ..).trans (by simp)
    · simp [p]
  have h := polynomial_pullback (Cost.atom Leaves.exp) p hd
  simpa [expGraph, p, add_comm] using h

private theorem exp_family {a : ℕ} (i j : Fin a → Fin n) (c : Fin a → ℝ) :
    Psi n {x | ∀ l, x (j l) = Real.exp (x (i l) * c l)} (n+2) (3*a) := by
  let S (l) := {x : RealSpace n | x (j l) = Real.exp (x (i l) * c l)}
  have h := (finite_sum_cost Finset.univ S (fun _ => 3) (by omega)
    (fun l _ => exp_cost (i l) (j l) (c l))).1
  have he : {x : RealSpace n | ∀ l, x (j l) = Real.exp (x (i l) * c l)} =
      ⋂ l ∈ (Finset.univ : Finset (Fin a)), S l := by ext; simp [S]
  rw [he]
  simpa [mul_comm] using h

/-- All the data in addition to the tuple are an axis and an exponent
for each radial power. There is no restriction on the exponents. -/
structure LogChart (n m s k q : ℕ) where
  tuple : Tuple n m s k
  axis : Fin q → Fin s
  exponent : Fin q → ℝ

namespace LogChart

variable (C : LogChart n m s k q)

def radial (i : Fin s) : Fin n := Fin.castLE C.tuple.euler i

theorem positive {x : RealSpace n} (hx : x ∈ realBox n s) (i : Fin s) :
    0 < x (C.radial i) := by
  simpa [radial, i.isLt] using (hx (C.radial i)).1

/-- The four blocks are arguments, tuple entries, logs and powers. -/
def data (x : RealSpace n) : RealSpace (n+m+(s+q)) :=
  Fin.append (Fin.append x (fun i => (C.tuple.value (liftReal x) i).re))
    (Fin.append (fun i => Real.log (x (C.radial i)))
      (fun j => x (C.radial (C.axis j)) ^ C.exponent j))

def argument (i : Fin n) : Fin (n+m+(s+q)) := (i.castAdd m).castAdd (s+q)

def entry (i : Fin m) : Fin (n+m+(s+q)) := (i.natAdd n).castAdd (s+q)

def logarithm (i : Fin s) : Fin (n+m+(s+q)) := (i.castAdd q).natAdd (n+m)

def power (i : Fin q) : Fin (n+m+(s+q)) := (i.natAdd s).natAdd (n+m)

@[simp] theorem data_argument (x : RealSpace n) (i : Fin n) : C.data x (argument i) = x i := by
  simp [data, argument]

@[simp] theorem data_entry (x : RealSpace n) (i : Fin m) :
    C.data x (entry i) = (C.tuple.value (liftReal x) i).re := by
  simp [data, entry]

@[simp] theorem data_logarithm (x : RealSpace n) (i : Fin s) :
    C.data x (logarithm i) = Real.log (x (C.radial i)) := by
  simp [data, logarithm]

@[simp] theorem data_power (x : RealSpace n) (i : Fin q) :
    C.data x (power i) = x (C.radial (C.axis i)) ^ C.exponent i := by
  simp [data, power]

/-- The tuple is used once, as a single contiguous block. Each
exponential test temporarily introduces at most two coordinates. -/
theorem data_cost :
    Psi (n+m+(s+q)) (C.data '' realBox n s) (max k (n+m+2) + (s+q)) (1+3*(s+q)) := by
  let T := front (Nat.le_add_right (n+m) (s+q)) ⁻¹' C.tuple.graph
  let U := {z : RealSpace (n+m+(s+q)) |
    ∀ i, z (argument (C.radial i)) = Real.exp (z (logarithm i))}
  let V := {z : RealSpace (n+m+(s+q)) |
    ∀ j, z (power j) = Real.exp (z (logarithm (C.axis j)) * C.exponent j)}
  have hu : Psi _ U (n+m+(s+q)+2) (3*s) := by
    simpa only [U, mul_one] using
      exp_family (n := n+m+(s+q)) logarithm (fun i => argument (C.radial i)) (fun _ => 1)
  have hv : Psi _ V (n+m+(s+q)+2) (3*q) :=
    exp_family (fun j => logarithm (C.axis j)) power C.exponent
  have he : C.data '' realBox n s = T ∩ U ∩ V := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨?_, fun i => ?_⟩, fun j => ?_⟩
      · simpa [T, data, Tuple.graph] using hx
      · simp only [data_argument, data_logarithm, Real.exp_log (C.positive hx _)]
      · simp only [data_logarithm, data_power, Real.rpow_def_of_pos (C.positive hx _)]
    · rintro ⟨⟨ht, hl⟩, hp⟩
      let x := fun i => z (argument i)
      change x ∈ realBox n s ∧ ∀ i, z (entry i) = (C.tuple.value (liftReal x) i).re at ht
      have hlog (i : Fin s) : Real.log (x (C.radial i)) = z (logarithm i) := by
        change Real.log (z (argument (C.radial i))) = _
        rw [hl i, Real.log_exp]
      refine ⟨x, ht.1, funext fun i => ?_⟩
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
        · exact C.data_argument x l
        · exact (C.data_entry x l).trans (ht.2 l).symm
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
        · exact (C.data_logarithm x l).trans (hlog l)
        · change C.data x (power l) = z (power l)
          rw [data_power, Real.rpow_def_of_pos (C.positive ht.1 _), hlog, hp l]
  rw [he]
  have ht := last_block (Cost.atom (Leaves.tuple C.tuple)) (s+q)
  exact ((ht.inter hu).inter hv).enlarge (by omega) (by omega)

/-- The free coordinates come first. Several points of the
chart may map to the same free point. -/
def image (S : Set (RealSpace (v+(n+m+(s+q))))) : Set (RealSpace v) :=
  {y | ∃ x ∈ realBox n s, Fin.append y (C.data x) ∈ S}

theorem image_cost {S : Set (RealSpace (v+(n+m+(s+q))))} (hS : Psi _ S F D) :
    Psi v (C.image S) (max (max k (n+m+2)+(s+q)+v) F) (1+3*(s+q)+D) := by
  let W := back (Nat.le_add_left (n+m+(s+q)) v) ⁻¹' (C.data '' realBox n s) ∩ S
  have he : C.image S = {y | ∃ z, Fin.append y z ∈ W} := by
    ext y
    simp only [image, mem_ofPred_eq, W, mem_inter_iff, mem_preimage, back_app, mem_image]
    constructor
    · rintro ⟨x, hx, hw⟩
      exact ⟨C.data x, ⟨x, hx, rfl⟩, hw⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, hw⟩
      exact ⟨x, hx, hw⟩
  rw [he]
  exact project_app ((first_block C.data_cost v).inter hS)

/-- Simultaneous polynomial constraints after log–power substitution.
The bound is unchanged by arbitrary constant linear combinations of
the output polynomials. -/
theorem equations_image_cost [Fintype ι] (p : ι → RPoly (v+(n+m+(s+q))))
    (hd : ∀ i, (p i).totalDegree ≤ d) :
    Psi v {y | ∃ x ∈ realBox n s, ∀ i, eval (Fin.append y (C.data x)) (p i) = 0}
      (max k (n+m+2)+(s+q)+v) (1+3*(s+q)+2*d) :=
  (C.image_cost (equations_cost p hd)).enlarge (by omega) le_rfl

end LogChart

end SharpPeriods.Boxes
