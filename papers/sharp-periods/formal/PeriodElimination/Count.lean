module

public import PeriodElimination.Power
public import PeriodHeight.Count

@[expose] public section

/-!
# Counting sign tests by their integer coefficient arrays
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Elimination

open scoped BigOperators

open SharpLN.Delineation SharpPeriods.Height Finset SharpPeriods.Connection MvPolynomial

variable {n d : ℕ}

def many (n d : ℕ) := (2*d+1)^((d+1)^n)

theorem card_tests (s : Finset (Poly n)) (hd : ∀ p ∈ s, p.totalDegree ≤ d)
    (hh : ∀ p ∈ s, Bound p d) : s.card ≤ many n d := by
  classical
  have hc (p : s) (e : Connection.Power n d) :
      ∃ z : ℤ, p.val.coeff e.val = (z : ℝ) ∧ z.natAbs ≤ d :=
    (hh _ p.2).coefficient e.val
  choose z he hb using hc
  let f (p : s) (e : Connection.Power n d) : Fin (2*d+1) :=
    ⟨(z p e + d).toNat, by have := hb p e; omega⟩
  have hi : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    ext e
    by_cases ht : e.degree ≤ d
    · let v : Connection.Power n d := ⟨e,ht⟩
      have := congrArg Fin.val (congrFun h v)
      change (z p v + d).toNat = (z q v + d).toNat at this
      have := hb p v
      have := hb q v
      exact (he p v).trans ((congrArg (fun a : ℤ => (a : ℝ))
        (show z p v = z q v by omega)).trans (he q v).symm)
    · rw [coeff_outside (hd _ p.2) ht,coeff_outside (hd _ q.2) ht]
  have hcard := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at hcard
  exact hcard.trans (Nat.pow_le_pow_right (by omega) (powers_le n d))

private theorem seed {s x : ℕ} (h : x ≤ s) : Within s 0 x := h

section
attribute [local irreducible] Within

theorem many_le {s : ℕ} (hs : 2 ≤ s) (hn : n ≤ s) (hd : d ≤ s) : Within s 3 (many n d) := by
  have h : Within s 0 1 := (seed hs).down (by omega)
  exact (((seed hs).mul (seed hd)).add h).pow (((seed hd).add h).pow (seed hn))

end

end SharpPeriods.Elimination
