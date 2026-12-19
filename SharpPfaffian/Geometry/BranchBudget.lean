module

public import SharpPfaffian.Geometry.Rate

@[expose] public section

/-!
# Bounds for a two-pass fiber selection

The second decomposition may have quadratically many inputs.
The format does not depend on the number of inputs.
-/

namespace SharpLN.Triangular

open Presentation

set_option autoImplicit false

variable {u : ℕ → ℕ} {e : Rate}

def secondFormat (u : ℕ → ℕ) (F : ℕ) := 16*(padded u F+1)

def branchFormat (u : ℕ → ℕ) := padded u ∘ secondFormat u

def branchExponent (u e : ℕ → ℕ) (F : ℕ) :=
  let a := secondFormat u F
  let s := 2*e F+a+2
  3*(s+(2*s+3)*e a)+2

theorem secondFormat_primrec (hu : Primrec u) : Primrec (secondFormat u) :=
  Primrec.nat_mul.comp (.const 16) (Primrec.succ.comp (padded_primrec hu))

theorem secondFormat_mono (hu : Monotone u) : Monotone (secondFormat u) :=
  fun _ _ h => Nat.mul_le_mul_left _ (Nat.succ_le_succ (padded_mono hu h))

theorem branchFormat_primrec (hu : Primrec u) : Primrec (branchFormat u) :=
  (padded_primrec hu).comp (secondFormat_primrec hu)

theorem branchFormat_mono (hu : Monotone u) : Monotone (branchFormat u) :=
  (padded_mono hu).comp (secondFormat_mono hu)

theorem Controlled.branch (he : Controlled e) (pu : Primrec u) (mu : Monotone u) :
    Controlled (fun h => branchExponent u (e h)) := by
  have pa := secondFormat_primrec pu
  have ma := secondFormat_mono mu
  have hs := (((const 2).mul he).add (fixed pa ma)).add (const 2)
  exact ((const 3).mul (hs.add ((((const 2).mul hs).add (const 3)).mul (he.shift pa ma)))).add (const 2)

theorem branch_degree (u e : ℕ → ℕ) (F D m : ℕ) (hm : m ≤ (1+D+2)^e F) :
    let J := secondFormat u F
    let d := (D+2)^e F
    let T := (d+1)*J+D
    m*(m*m+1+T+2)^e J * (d+(T+2)^e J+2) ≤ (D+2)^branchExponent u e F := by
  let J := secondFormat u F
  let b := D+2
  let d := b^e F
  let T := (d+1)*J+D
  let s := 2*e F+J+2
  let t := s+(2*s+3)*e J
  have hb : 2 ≤ b := by unfold b; omega
  have hpow (i : ℕ) : 1 ≤ b^i := Nat.one_le_pow _ _ (by omega)
  have hm' : m ≤ b^s := by
    have h₁ : m ≤ b^(2*e F) := by
      rw [pow_mul]
      exact hm.trans (Nat.pow_le_pow_left (by unfold b; nlinarith) _)
    exact h₁.trans (Arity.power_le hb (by unfold s; omega))
  have hd : d ≤ b^s := Arity.power_le hb (by unfold s; omega)
  have hJ : J ≤ b^s := (Nat.le_succ J).trans
    ((Arity.index_le_power hb J).trans (Arity.power_le hb (by unfold s; omega)))
  have hD : D ≤ b^s := (show D ≤ b^1 by simp [b]).trans (Arity.power_le hb (by unfold s; omega))
  have hsum : m*m+1+T+2 ≤ b^(2*s+3) := by
    have h₁ := Nat.mul_le_mul hm' hm'
    have h₂ := Nat.mul_le_mul hd hJ
    have h₃ := Nat.mul_le_mul_left (b^(2*s)) (show 8 ≤ b^3 from Nat.pow_le_pow_left hb 3)
    have h₄ := Arity.power_le hb (show s ≤ s+s by omega)
    have h₅ := hpow s
    rw [← pow_add,show 2*s = s+s by omega] at h₃
    rw [← pow_add] at h₁ h₂
    unfold T; rw [add_mul,one_mul,show 2*s = s+s by omega]
    omega
  have hst : b^s ≤ b^t := Arity.power_le hb (Nat.le_add_right _ _)
  have hk : (m*m+1+T+2)^e J ≤ b^t :=
    ((Nat.pow_le_pow_left hsum _).trans_eq (pow_mul _ _ _).symm).trans
      (Arity.power_le hb (Nat.le_add_left _ _))
  have hh : d+(T+2)^e J+2 ≤ b^(t+2) := by
    have h₁ := (Nat.pow_le_pow_left (show T+2 ≤ m*m+1+T+2 by omega) _).trans hk
    have h₂ := Nat.mul_le_mul_left (b^t) (show 4 ≤ b^2 from Nat.pow_le_pow_left hb 2)
    have := hpow t
    rw [← pow_add] at h₂
    omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul (hm'.trans hst) hk) hh
  rw [← pow_add,← pow_add,show t+t+(t+2) = 3*t+2 by omega] at h
  exact h

end SharpLN.Triangular
