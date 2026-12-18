module

public import SharpLN.Regrading
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Computability.Primrec.List

@[expose] public section

/-!
# Primitive recursive polynomial bounds

In Definition 1.39 of Binyamini, Novikov and Zak the
polynomial itself must depend primitive recursively on
format. List the coefficients of (X+2)^e in increasing
order of degree. The same polynomial evaluated at D+N
gives the count in sharp cell decomposition.
-/

namespace SharpLN.Filtration

set_option autoImplicit false

noncomputable section

private theorem factorial_primrec : Primrec Nat.factorial := by
  let f : ℕ → ℕ → ℕ := fun n a => (n+1)*a
  have h : Primrec₂ f := Primrec.nat_mul.comp₂ (Primrec.succ.comp₂ .left) .right
  refine (Primrec.nat_rec₁ 1 h).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.factorial_succ,f,ih]

private theorem choose_primrec : Primrec₂ Nat.choose := by
  let g : ℕ × ℕ → ℕ := fun p =>
    p.1.factorial / (p.2.factorial * (p.1-p.2).factorial)
  have hg : Primrec g := Primrec.nat_div.comp (factorial_primrec.comp .fst)
    (Primrec.nat_mul.comp (factorial_primrec.comp .snd)
      (factorial_primrec.comp (Primrec.nat_sub.comp .fst .snd)))
  have h : Primrec (fun p : ℕ × ℕ => if p.2 ≤ p.1 then g p else 0) :=
    Primrec.ite (Primrec.nat_le.comp .snd .fst) hg (.const _)
  refine h.to₂.of_eq fun n k => ?_
  by_cases hk : k ≤ n
  · simpa [hk,g] using (Nat.choose_eq_factorial_div_factorial hk).symm
  simp [hk,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

def boundPoly (e : ℕ) : Polynomial ℕ := (Polynomial.X + Polynomial.C 2)^e

theorem boundPoly_eval (e d : ℕ) : (boundPoly e).eval d = (d+2)^e := by
  simp [boundPoly]

theorem boundPoly_coeff (e i : ℕ) : (boundPoly e).coeff i = 2^(e-i) * e.choose i := by
  simpa only [boundPoly,Nat.cast_id] using Polynomial.coeff_X_add_C_pow (2 : ℕ) e i

theorem boundPoly_degree (e : ℕ) : (boundPoly e).natDegree = e := by
  rw [boundPoly,Polynomial.natDegree_pow,Polynomial.natDegree_X_add_C,mul_one]

theorem boundPoly_ne_zero (e : ℕ) : boundPoly e ≠ 0 := by
  intro h
  have he := boundPoly_eval e 0
  simp [h] at he
  exact (pow_pos (by omega : 0 < (2 : ℕ)) e).ne he

def boundPolyCode (e : ℕ) : List ℕ :=
  (List.range ((boundPoly e).natDegree+1)).map (boundPoly e).coeff

theorem boundPolyCode_primrec : Primrec boundPolyCode := by
  have hp : Primrec₂ (fun x y : ℕ => x^y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hg : Primrec₂ (fun e i => (boundPoly e).coeff i) := by
    refine (Primrec.nat_mul.comp₂ (hp.comp₂ (.const 2) Primrec.nat_sub) choose_primrec).of_eq ?_
    exact fun e i => (boundPoly_coeff e i).symm
  refine (Primrec.list_map (Primrec.list_range.comp Primrec.succ) hg).of_eq ?_
  intro e
  simp only [boundPolyCode,boundPoly_degree]

theorem primitive_polynomial {E : ℕ → ℕ} (h : Primrec E) : Primrec (boundPolyCode ∘ E) :=
  boundPolyCode_primrec.comp h

end

end SharpLN.Filtration
