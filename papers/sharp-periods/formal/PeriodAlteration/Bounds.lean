module

public import Mathlib.Computability.Primrec.Basic
public import PeriodAlteration.Sweep

@[expose] public section

/-!
# Primitive recursion for the order bound
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## An explicit dimension and degree bound for the vanishing order
-/

section Limits

namespace Bounds

variable {n a b d D : ℕ}

theorem descend_all (P : Probe.Source n d D) : Nonempty (Probe.Projection P) := by
  by_cases h : d = 0
  · subst d
    exact ⟨⟨1,one_ne_zero,by simp,fun _ _ _ _ => by omega,fun _ _ _ _ _ _ => by omega⟩⟩
  exact Probe.descend P (Nat.pos_of_ne_zero h)

theorem cap_le {a b : ℕ} (h : a ≤ b) (hb : 0 < b) : Probe.cap a a ≤ Probe.cap b b := by
  have hp : a^a ≤ b^b := (Nat.pow_le_pow_left h a).trans (Nat.pow_le_pow_right hb h)
  unfold Probe.cap
  gcongr

def grow (D : ℕ) := D + Probe.cap (D+1) (D+1)

def depth (n D : ℕ) := grow^[n] D

def width (z : ℕ) := (2*Clusters.common z+1)*(z+1)

def bound (n D : ℕ) := width (depth n D) ^ n

theorem input_le (n D : ℕ) : D ≤ depth n D := by
  induction n generalizing D with
  | zero => exact le_rfl
  | succ n ih =>
    exact (Nat.le_add_right D _).trans (ih (grow D))

theorem descend_le (h : d ≤ D) : Probe.cap d d ≤ grow D :=
  (cap_le (h.trans (Nat.le_succ D)) (Nat.succ_pos D)).trans (Nat.le_add_left ..)

theorem common_mono : Monotone Clusters.common :=
  fun _ _ h => Nat.le_of_dvd (Clusters.common_pos _) (Clusters.common_dvd h)

theorem width_pos (z : ℕ) : 0 < width z := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem step {z K : ℕ} (hd : d ≤ z) (hk : 0 < K) :
    Blow.limit (K*Clusters.common d) d 0 ≤ K*width z := by
  unfold Blow.limit width
  calc
    _ ≤ 2*(0+K*Clusters.common z*(z+1))+K*(z+1) := by
      have hc := common_mono hd
      have hh : d ≤ z+1 := hd.trans (Nat.le_succ _)
      have hle := hh.trans (Nat.le_mul_of_pos_left _ hk)
      gcongr
    _ = _ := by ring

def Solvable (n D M : ℕ) : Prop :=
  ∀ (P : Boxes.CPoly n), P ≠ 0 → P.totalDegree ≤ D →
    ∀ (I : Type) (U : Ultrafilter I) (v : I → Space n) (x : Space n), Tendsto v U (𝓝 x) →
      Blow.Solved n U v x (pol P) M

theorem solvable (n D : ℕ) : Solvable n D (bound n D) := by
  induction n generalizing D with
  | zero =>
    intro P hp _ I U v x hv
    have hx : x = 0 := Subsingleton.elim _ _
    subst x
    have he : pol P 0 ≠ 0 := fun h => nonzero_poly hp 0 (.of_forall fun t => by
      change pol P t = 0
      rw [Subsingleton.elim t 0,h])
    exact ⟨Passage.identity hv,(Bounded.unit ((PolyMap.mv P).regular 0) he).mono (Nat.zero_le _)⟩
  | succ n ih =>
    intro P hp hD I U v x hv
    obtain ⟨z,hz,hz'⟩ := Sweep.pick hp
    let F := Sweep.monic P z
    let A := Sweep.passage z hz' hv
    obtain ⟨S⟩ := descend_all F
    have hs := ih (grow D) S.A S.nonzero (S.degree.trans (descend_le hD)) I U (fun t => (A.seq t).1)
      (Sweep.back z x).1 (continuousAt_fst.tendsto.comp A.tends)
    have ht := Blow.cylinder S hs A.tends
    have hb : Blow.limit (bound n (grow D)*Clusters.common P.totalDegree) P.totalDegree 0 ≤
        bound (n+1) D := by
      have hd' := hD.trans (input_le (n+1) D)
      have hk : 0 < bound n (grow D) := pow_pos (width_pos _) _
      exact step hd' hk
    apply Blow.solve A
    apply ((ht.mono hb).unit (Regular.const _ _) hz).congr
    exact .of_forall fun p => (Sweep.monic_eq P z hz p).symm

end Bounds

end Limits

/-!
## Primitive recursion for the order bound
-/

section Primitive

namespace Bounds

theorem pow_pr : Primrec₂ (fun m n : ℕ => m^n) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem factorial_pr : Primrec Nat.factorial := by
  let f : ℕ → ℕ → ℕ := fun n a => (n+1)*a
  have h : Primrec₂ f := Primrec.nat_mul.comp₂ (Primrec.succ.comp₂ .left) .right
  refine (Primrec.nat_rec₁ 1 h).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.factorial_succ,f,ih]

theorem common_pr : Primrec Clusters.common := by
  let f : ℕ → ℕ → ℕ := fun n a => (n+1).factorial*a
  have h : Primrec₂ f := Primrec.nat_mul.comp₂ (factorial_pr.comp₂ (Primrec.succ.comp₂ .left)) .right
  refine (Primrec.nat_rec₁ 1 h).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [Clusters.common,f,ih]

theorem grow_pr : Primrec grow := by
  have h : Primrec (fun t => Probe.cap t t) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) (pow_pr.comp .succ (.const 3)))
      (Primrec.nat_mul.comp (pow_pr.comp .id .id) (Primrec.nat_mul.comp (Primrec.nat_mul.comp .id .id) .succ))
  exact Primrec.nat_add.comp .id (h.comp .succ)

theorem depth_pr : Primrec₂ depth :=
  Primrec.nat_iterate .fst .snd (grow_pr.comp₂ .right)

theorem width_pr : Primrec width :=
  Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) common_pr)) .succ

theorem bound_pr : Primrec₂ bound :=
  pow_pr.comp₂ (width_pr.comp₂ depth_pr) .left

end Bounds

end Primitive

end
end SharpPeriods.Alteration
