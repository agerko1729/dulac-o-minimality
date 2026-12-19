module

public import SharpLN.PresentationCosts
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Primitive recursive budgets for an induction on arity (§9.3)

A bounded number of invocations of the induction hypothesis
can occur consecutively, at larger formats. We bound the
length of this computation by a function of arity alone,
then iterate a fixed primitive recursive budget increase.
Counts and individual degrees use different bases.
-/

namespace SharpLN.Presentation.Arity

open LN Filtration

set_option autoImplicit false

variable {H : ℕ → ℕ} {f g b e : ℕ}

def grow (H : ℕ → ℕ) (f : ℕ) := (1024*(f+8)) * (H (f+1) + 1)

theorem grow_mono (h : Monotone H) : Monotone (grow H) :=
  fun _ _ hh => Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right hh _))
    (Nat.succ_le_succ (h (Nat.succ_le_succ hh)))

theorem grow_primrec (h : Primrec H) : Primrec (grow H) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const _) (Primrec.nat_add.comp .id (.const _)))
    (Primrec.succ.comp (h.comp Primrec.succ))

theorem grow_large (H : ℕ → ℕ) (f : ℕ) : 1024*(f+8) ≤ grow H f :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem grow_query (H : ℕ → ℕ) (f : ℕ) : H (f+1) ≤ grow H f := by
  unfold grow
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem grow_le (H : ℕ → ℕ) (f : ℕ) : f ≤ grow H f := by have := grow_large H f; omega

theorem power_le (hb : 2 ≤ b) (h : f ≤ g) : b^f ≤ b^g :=
  Nat.pow_le_pow_right (by omega) h

theorem index_le_power (hb : 2 ≤ b) (f : ℕ) : f+1 ≤ b^f := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [pow_succ]
    have hh := Nat.mul_le_mul ih hb
    omega

theorem expand_linear (H : ℕ → ℕ) (hb : 2 ≤ b) (f : ℕ) :
    1024*(b^f+f+1) ≤ b^grow H f := by
  have hi := index_le_power hb f
  have hk : 2048 ≤ b^11 := Nat.pow_le_pow_left hb 11
  have hp := Nat.mul_le_mul_left (b^f) hk
  rw [← pow_add] at hp
  have h := grow_large H f
  exact le_trans (by omega) (power_le hb (show f+11 ≤ grow H f by omega))

theorem expand_product (H : ℕ → ℕ) (hb : 2 ≤ b) (f : ℕ) :
    16*(b^f*b^f)+1 ≤ b^grow H f := by
  have hk : 32 ≤ b^5 := Nat.pow_le_pow_left hb 5
  have hp := Nat.mul_le_mul_left (b^(f+f)) hk
  rw [← pow_add] at hp
  have h := grow_large H f
  have hi := index_le_power hb (f+f)
  rw [← pow_add]
  exact le_trans (by omega) (power_le hb (show f+f+5 ≤ grow H f by omega))

theorem expand_power (hb : 2 ≤ b) (he : e ≤ H (f+1)) :
    (b^f+4)^e ≤ b^grow H f := by
  have hk : 8 ≤ b^3 := Nat.pow_le_pow_left hb 3
  have hp := Nat.mul_le_mul_left (b^f) hk
  rw [← pow_add] at hp
  have hi := index_le_power hb f
  have hq := Nat.pow_le_pow_left (show b^f+4 ≤ b^(f+3) by omega) e
  rw [← pow_mul] at hq
  exact hq.trans (power_le hb (Nat.mul_le_mul (by omega) (by omega)))

def iter (H : ℕ → ℕ) (f i : ℕ) : ℕ := Nat.rec f (fun _ a => grow H a) i

theorem iter_next (H : ℕ → ℕ) (f i : ℕ) : iter H f (i+1) = grow H (iter H f i) := rfl

theorem iter_append (H : ℕ → ℕ) (f i j : ℕ) :
    iter H f (i+j) = iter H (iter H f i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc,iter_next,iter_next,ih]

theorem iter_mono (H : ℕ → ℕ) (f : ℕ) : Monotone (iter H f) :=
  monotone_nat_of_le_succ fun _ => grow_le _ _

theorem iter_le (H : ℕ → ℕ) (f i : ℕ) : f ≤ iter H f i :=
  iter_mono H f (Nat.zero_le i)

theorem iter_primrec (h : Primrec H) : Primrec₂ (iter H) :=
  Primrec.nat_rec .id ((grow_primrec h).comp₂ (Primrec.snd.comp₂ .right))

theorem iter_format (h : Monotone H) (i : ℕ) : Monotone (fun f => iter H f i) := by
  intro a b hab
  induction i with
  | zero => exact hab
  | succ i hi => exact grow_mono h hi

def depth (n : ℕ) := iter (fun _ => 0) 1 n

theorem depth_next (n : ℕ) : 3*depth n+32 ≤ depth (n+1) := by
  have hh := grow_large (fun _ => 0) (depth n)
  change 3*depth n+32 ≤ grow (fun _ => 0) (depth n)
  omega

theorem depth_mono : Monotone depth := iter_mono _ _

def total (H : ℕ → ℕ) (F : ℕ) := iter H (F+1) (depth F)

theorem total_primrec (h : Primrec H) : Primrec (total H) :=
  (iter_primrec h).comp Primrec.succ ((iter_primrec (.const 0)).comp (.const 1) .id)

theorem total_mono (h : Monotone H) : Monotone (total H) := fun _ _ hh =>
  (iter_format h _ (Nat.succ_le_succ hh)).trans (iter_mono H _ (depth_mono hh))

end SharpLN.Presentation.Arity
