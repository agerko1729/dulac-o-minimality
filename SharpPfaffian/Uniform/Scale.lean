module

public import SharpLN.CompactBudgets

@[expose] public section

/-!
# Format and degree in the two arity inductions

At format `f` use the degree base `b ^ weight f (H f)`. An increase
of format from `f` to `grow U f` absorbs one application of the
old degree budget, even if `H` grows arbitrarily fast. The length
of the computation and all arguments at which it reads `H` are
bounded independently of `H`.
-/

namespace SharpLN.Uniform

open Presentation Presentation.Arity Presentation.CompactInduction

set_option autoImplicit false

variable {H U : ℕ → ℕ} {b c f g h k : ℕ}

def factor (f h : ℕ) := 1024*(f+8)*(128+h+h+(4+(2*(f+1)+4))*(h+2)+1)

def weight (f h : ℕ) := factor f h ^ (f+1)

def rate (f h : ℕ) := weight f h * f

theorem factor_mono (hf : f ≤ g) (hh : h ≤ k) : factor f h ≤ factor g k := by
  have hp : (4+(2*(f+1)+4))*(h+2) ≤ (4+(2*(g+1)+4))*(k+2) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact Nat.mul_le_mul (by omega) (by omega)

theorem factor_pos (f h : ℕ) : 0 < factor f h :=
  Nat.mul_pos (by omega) (by omega)

theorem weight_mono (hf : f ≤ g) (hh : h ≤ k) : weight f h ≤ weight g k :=
  (Nat.pow_le_pow_left (factor_mono hf hh) _).trans
    (Nat.pow_le_pow_right (factor_pos _ _) (Nat.succ_le_succ hf))

theorem rate_mono (hf : f ≤ g) (hh : h ≤ k) : rate f h ≤ rate g k :=
  Nat.mul_le_mul (weight_mono hf hh) hf

theorem factor_primrec : Primrec₂ factor := by
  have hf : Primrec (fun p : ℕ × ℕ => 1024*(p.1+8)) :=
    Primrec.nat_mul.comp (.const _) (Primrec.nat_add.comp .fst (.const _))
  have hi : Primrec (fun p : ℕ × ℕ => 4+(2*(p.1+1)+4)) :=
    Primrec.nat_add.comp (.const _) (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (.const _) (Primrec.succ.comp .fst)) (.const _))
  have hp := Primrec.nat_mul.comp hi (Primrec.nat_add.comp .snd (.const 2))
  have hh : Primrec (fun p : ℕ × ℕ => 128+p.2+p.2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (.const _) .snd) .snd
  exact (Primrec.nat_mul.comp hf (Primrec.succ.comp (Primrec.nat_add.comp hh hp))).to₂

theorem weight_primrec : Primrec₂ weight :=
  ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (factor_primrec.comp .fst .snd)
    (Primrec.succ.comp .fst)).to₂

theorem rate_primrec : Primrec₂ rate :=
  (Primrec.nat_mul.comp (weight_primrec.comp .fst .snd) .fst).to₂

def radix (H : ℕ → ℕ) (b f : ℕ) := b ^ weight f (H f)

abbrev size (H : ℕ → ℕ) (b f : ℕ) := radix H b f ^ f

theorem size_eq (H : ℕ → ℕ) (b f : ℕ) : size H b f = b ^ rate f (H f) :=
  (pow_mul _ _ _).symm

theorem le_radix (hb : 2 ≤ b) (H : ℕ → ℕ) (f : ℕ) : b ≤ radix H b f := by
  have hw : 1 ≤ weight f (H f) := Nat.one_le_pow _ _ (factor_pos f (H f))
  simpa only [radix, pow_one] using power_le hb hw

theorem radix_large (hb : 2 ≤ b) (H : ℕ → ℕ) (f : ℕ) : 2 ≤ radix H b f :=
  hb.trans (le_radix hb H f)

theorem radix_mono (hh : Monotone H) (hb : 2 ≤ b) (hf : f ≤ g) :
    radix H b f ≤ radix H b g :=
  power_le hb (weight_mono hf (hh hf))

theorem size_mono (hh : Monotone H) (hb : 2 ≤ b) (hf : f ≤ g) :
    size H b f ≤ size H b g := by
  rw [size_eq, size_eq]
  exact power_le hb (rate_mono hf (hh hf))

theorem size_base (H : ℕ → ℕ) (hb : b ≤ c) (f : ℕ) : size H b f ≤ size H c f :=
  Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _

theorem linear (hh : Monotone H) (hb : 2 ≤ b) (U : ℕ → ℕ) (f : ℕ) :
    1024*(size H b f+f+1) ≤ size H b (grow U f) :=
  (expand_linear U (radix_large hb H f) f).trans
    (Nat.pow_le_pow_left (radix_mono hh hb (grow_le U f)) _)

theorem square (hh : Monotone H) (hb : 2 ≤ b) (U : ℕ → ℕ) (f : ℕ) :
    16*(size H b f*size H b f)+1 ≤ size H b (grow U f) :=
  (expand_product U (radix_large hb H f) f).trans
    (Nat.pow_le_pow_left (radix_mono hh hb (grow_le U f)) _)

/-- This majorant is used only for degree estimates. -/
abbrev degreeMajor (H : ℕ → ℕ) := major H (fun _ => 0) H

theorem degree_major (hh : Monotone H) : Majorant (degreeMajor H) H :=
  common_majorant hh monotone_const hh

theorem degree_step (hh : Monotone H) (hf : (f+1)+(f+1) ≤ g) :
    grow (degreeMajor H) f ≤ factor g (H g) := by
  have hl := hh (show f+1 ≤ g by omega)
  have hp : interExponent H (f+1) ≤ (4+(2*(g+1)+4))*(H g+2) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add_right (hh hf) _)
  dsimp only [grow, degreeMajor, major, factor]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- One step of the previous degree estimate fits in the new base.
Its arguments to the source rate are at most the new format. -/
theorem absorb (hh : Monotone H) (hb : 2 ≤ b) (U : ℕ → ℕ) (f : ℕ) :
    radix H b f ^ grow (degreeMajor H) f ≤ size H b (grow U f) := by
  let g := grow U f
  have hg := grow_large U f
  have hfg : f ≤ g := grow_le U f
  have hm : factor f (H f) ≤ factor g (H g) := factor_mono hfg (hh hfg)
  have hs := degree_step hh (show (f+1)+(f+1) ≤ g by omega)
  have hp : weight f (H f) * grow (degreeMajor H) f ≤ weight g (H g) := by
    unfold weight
    have h₁ := Nat.mul_le_mul (Nat.pow_le_pow_left hm (f+1)) hs
    rw [← pow_succ] at h₁
    exact h₁.trans (Nat.pow_le_pow_right (factor_pos _ _) (by omega))
  rw [size_eq, radix, ← pow_mul]
  exact power_le hb (hp.trans (Nat.le_mul_of_pos_right _ (show 0 < g by omega)))

end SharpLN.Uniform
