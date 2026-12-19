module

public import PeriodFlat.Coordinates
public import PeriodFlat.Clear

@[expose] public section

/-!
# Cleared moment matrices over the original coefficient space

The only denominator is a power of the pivot minor. Clearing
it produces polynomial matrices of explicitly bounded degree.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Flat

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Volumes


namespace Volume

variable {m d l : ℕ}

abbrev R (m d l : ℕ) := Poly (arity m d l)

def pivotSize (m d l : ℕ) := (l+2)*count m d (l+2)

def power (m d l : ℕ) := limit m d (l+2) + 1

def inputSize (m d l : ℕ) := power m d l * (pivotSize m d l + 1)

def coords (h : R m d l) : Extended m d (l+2) → R m d l
  | none => 1
  | some a => h * X (index m d l a)

def base (A : Raw m d l) (h : R m d l) (hn : h ≠ 0) : Data (arity m d l) (J m d l) where
  den := h^power m d l
  nonzero := pow_ne_zero _ hn
  num a := Matrix.of fun i k => clearDen h (coords h) (power m d l) (ordered A a i k)

variable {T : Pivot m d (l+2)} {A : Raw m d l} (hA : System T A) {h : R m d l} (hn : h ≠ 0)

theorem base_regular : (base A h hn).regular = {x | eval x h ≠ 0} := by
  ext x
  simp [Data.regular, base, power]

include hA

theorem degree (hh : h.totalDegree ≤ pivotSize m d l) : (base A h hn).size (inputSize m d l) := by
  have hh' := hh.trans (Nat.le_succ _)
  have hc (a) : (coords h a).totalDegree ≤ pivotSize m d l + 1 := by
    cases a with
    | none => simp [coords]
    | some a =>
      exact (totalDegree_mul _ _).trans (Nat.add_le_add hh (by simp))
  exact ⟨pow_degree hh' _, fun a i j => clear_degree h (coords h) hh' hc
    ((hA.degree _ _ _).trans (Nat.le_succ _))⟩

theorem solution (he : ∀ x, eval x h = T.discriminant (decode x)) {U : Set (Space m d l)}
    (hu : U ⊆ (base A h hn).regular) (hb : ∀ x ∈ U, Transport.Boundary (decode x)) :
    (base A h hn).Solution U moments := by
  have nz (x) (hx : x ∈ U) : eval x h ≠ 0 := by rw [base_regular] at hu; exact hu hx
  have hx' (x) (hx : x ∈ U) : decode x ∈ T.regular := by
    change T.discriminant (decode x) ≠ 0
    rw [← he]
    exact nz _ hx
  refine ⟨hu, fun x hx k => (deriv_moment hA (hx' x hx) (hb x hx) k).differentiableAt, ?_⟩
  intro x hx j
  have hc : ∀ a, eval x (coords h a) = eval x h * T.lift (decode x) a := by
    rintro (_ | a)
    · simp [coords, Pivot.lift, ← he, nz _ hx]
    · simp [coords, Pivot.lift, flatten, decode]
  funext i
  change eval x (h^power m d l) * dv j moments x i = ∑ k,
    eval x (clearDen h (coords h) (power m d l) (ordered A j i k)) * moments x k
  rw [map_pow, dv_moment hA (hx' x hx) (hb x hx), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hh : (ordered A j i k).totalDegree ≤ power m d l :=
    (hA.degree _ _ _).trans (Nat.le_succ _)
  rw [clear_eval h (coords h) hc hh, mul_assoc]

end Volume

end SharpPeriods.Flat
