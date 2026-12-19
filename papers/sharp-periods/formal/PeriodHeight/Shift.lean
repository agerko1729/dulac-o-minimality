module

public import PeriodHeight.Lifts
public import PeriodConnection.Split

@[expose] public section

/-!
# Shifting one column

Split the exponent of the moment. One part joins the parameter direction
in the truncated system. The other multiplies the computed field.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial

variable {m d q k n : ℕ}

theorem split_exp (e : Fin m →₀ ℕ) (b : ℕ) (he : e.degree ≤ k+b) :
    ∃ u : Power m k, ∃ v : Power m b, e = v.val + u.val := by
  obtain ⟨u, r, hr, he⟩ := split_power b e he
  have hm : e ∈ (r * monomial u.val 1).support := by rw [← he]; simp
  obtain ⟨a, ha, v, hv, he'⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  have h : v = u.val := by symm; simpa using hv
  exact ⟨u, ⟨a, (le_totalDegree ha).trans hr⟩, h ▸ he'.symm⟩

theorem shift (j : Slot m d q) (e : States m d q) :
    ∃ t : Power m d, ∃ i : Key m d q, mon e • units j = mon t • units i := by
  have hc : cutoff m d q = excess m d q + d := cutoff_eq (by have := j.1.isLt; omega)
  obtain ⟨w,t,ht⟩ := split_exp e.val d (e.prop.trans_eq hc)
  let a := w.val + j.2.val
  have ha : a.degree ≤ cutoff m d q := by
    rw [hc, show a = _ + _ from rfl, map_add]
    exact Nat.add_le_add w.prop j.2.prop
  refine ⟨t, (j.1,⟨a,ha⟩), funext fun k => ?_⟩
  simp only [mon, units, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_zero,
    monomial_mul_monomial, one_mul, ht, a, add_assoc]

variable (f : Slot m d q → Fin n) (x : Flat.Point n)

def move (t : Power m d) (i : Key m d q) :=
  (-2 : ℝ) • (mon t • liftNum f x i)

def den : Poly n := C 2 * minorPoly f

theorem move_equation (t : Power m d) (i : Key m d q) :
    balance (poly (read f x)) (move f x t i) = -(eval x (den f) • (mon t • units i)) := by
  rw [move, balance_scale, show balance (poly (read f x)) (mon t • liftNum f x i) =
      mon t • balance (poly (read f x)) (liftNum f x i) from combine_mul ..,
    lift_equation, den, map_mul, eval_C, smul_comm (mon t), smul_smul, neg_mul, neg_smul]

theorem den_good : Good (den f) (deg m d q) (2 * minorSize m d q) := by
  simpa only [Nat.zero_add, Nat.cast_ofNat, den] using (Good.num 2).mul (minor_good f)

theorem den_nonzero (e : Slot m d q ≃ Fin n) (hd : 0 < d) : den e ≠ 0 :=
  mul_ne_zero (by simp) (nonzero e hd)

end SharpPeriods.Height
