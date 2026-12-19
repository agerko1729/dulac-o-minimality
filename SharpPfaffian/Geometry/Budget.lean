module

public import SharpPfaffian.Geometry.Estimate
public import SharpLN.ArityCosts

@[expose] public section

/-!
# Format and exponent bookkeeping for the relative geometry

The function `padded` pays for the extra distance coordinate
and compact box and the explicit linear degree overhead. The
format passed to a subproblem is independent of the exponent
of the previous stage.
-/

namespace SharpLN.Triangular

open LN Presentation Set Function

set_option autoImplicit false

variable {u q e : ℕ → ℕ} {m F D c : ℕ}

def padded (u : ℕ → ℕ) (F : ℕ) := u F + 16*F + 16

theorem padded_mono (h : Monotone u) : Monotone (padded u) := by
  intro i j hi
  have := h hi
  unfold padded
  omega

theorem padded_primrec (h : Primrec u) : Primrec (padded u) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp h (Primrec.nat_mul.comp (.const 16) .id)) (.const 16)

theorem le_padded (u : ℕ → ℕ) (F : ℕ) : F ≤ padded u F := by unfold padded; omega

theorem padding (q : ℕ → ℕ) (F D : ℕ) :
    64 * ((D+2)^q F + D + F + 1) ≤ (D+2)^padded q F := by
  let b := D+2
  let k := q F+F+1
  have hb : 2 ≤ b := by unfold b; omega
  have hp : b^q F ≤ b^k := Arity.power_le hb (by unfold k; omega)
  have hF : F+1 ≤ b^k :=
    (Arity.index_le_power hb F).trans (Arity.power_le hb (by unfold k; omega))
  have hD : D ≤ b^k := (show D ≤ b^1 by simp [b]).trans (Arity.power_le hb (by unfold k; omega))
  calc
    _ ≤ b^k * 256 := by change 64*(b^q F+D+F+1) ≤ _; omega
    _ ≤ b^(k+8) := by rw [pow_add b k 8]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 8)
    _ ≤ _ := Arity.power_le hb (by unfold k padded; omega)

def relativePower (u q e : ℕ → ℕ) (F : ℕ) := ExpCrossing.exponent (padded u) (padded q) e F F

theorem relativePower_primrec (hu : Primrec u) (hq : Primrec q) (he : Primrec e) :
    Primrec (relativePower u q e) := estimate_primrec (padded_primrec hu) (padded_primrec hq) he

theorem relativePower_mono (hu : Monotone u) (hq : Monotone q) (he : Monotone e) :
    Monotone (relativePower u q e) := by
  intro F G h
  have ht : Monotone (fun j => ((padded u)^[j]) G) := monotone_nat_of_le_succ fun j => by
    rw [Function.iterate_succ_apply']; exact le_padded _ _
  have hi : ((padded u)^[F]) F ≤ ((padded u)^[G]) G := ((padded_mono hu).iterate F h).trans (ht h)
  have ha := padded_mono hq hi
  have hb := he hi
  unfold relativePower ExpCrossing.exponent
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) h)) (by omega)

def startFormat (F : ℕ) := 3*F+2

def startDegree (F : ℕ) := padded (fun m => 3*m+4) F

theorem startFormat_primrec : Primrec startFormat :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 3) .id) (.const 2)

theorem startDegree_primrec : Primrec startDegree :=
  padded_primrec (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 3) .id) (.const 4))

theorem startFormat_mono : Monotone startFormat := by intro i j hi; unfold startFormat; omega

theorem startDegree_mono : Monotone startDegree := by intro i j hi; dsimp [startDegree,padded]; omega

def atSource (q : ℕ → ℕ) (F : ℕ) := startDegree F * q (startFormat F)

theorem atSource_primrec (hq : Primrec q) : Primrec (atSource q) :=
  Primrec.nat_mul.comp startDegree_primrec (hq.comp startFormat_primrec)

theorem atSource_mono (hq : Monotone q) : Monotone (atSource q) :=
  fun _ _ h => Nat.mul_le_mul (startDegree_mono h) (hq (startFormat_mono h))

theorem atSource_le (q : ℕ → ℕ) (h : c+2 ≤ (D+2)^startDegree F) :
    (c+2)^q (startFormat F) ≤ (D+2)^atSource q F := by
  rw [atSource,pow_mul]
  exact Nat.pow_le_pow_left h _

end SharpLN.Triangular
