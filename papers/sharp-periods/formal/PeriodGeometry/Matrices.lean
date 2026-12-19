module

public import PeriodGeometry.Sector
public import PeriodGeometry.Expansion

@[expose] public section

/-!
# Undoing the logarithmic gauge

Only the eigenvalues of the commuting monodromy logarithms need
to lie in the unit real interval. Arbitrary constant matrices
from the choice of basis introduce no degree charge. Even
commutativity is unnecessary for the formula for an ordered
product of matrix exponentials.
-/

noncomputable section

set_option autoImplicit false

open Matrix SharpLN.LN SharpPeriods.Exponential

namespace SharpPeriods.Boxes

variable {n m d s q B v r : ℕ}

/-- The graph argument permits the whole real interval [-1,1]. -/
def UnitSpectrum (M : Mat r) : Prop := ∀ a, (endo M).HasEigenvalue a → a.im = 0 ∧ |a.re| ≤ 1

namespace Angles

open LogChart (Output)

variable (A : Angles n s q) (G : ComplexSystem n m s d B 8) (t : ℕ)

local notation "N" => n+n

/-- Each of the residue eigenvalues occurs as a frequency on
its own Euler axis. -/
def Matches (M : Fin s → Mat r) : Prop :=
  ∀ i, ∃ β : Fin r → Fin q, (∀ j, A.axis (β j) = i) ∧
    ∀ a, (endo (M i)).HasEigenvalue a → ∃ j, (A.frequency (β j) : ℂ) = a

/-- Keep the same sector and choose at most `r` frequencies
per angle, with zero padding. -/
theorem choose_frequencies {M : Fin s → Mat r} (h : ∀ i, UnitSpectrum (M i)) :
    ∃ A' : Angles n s (s*r), A'.point = A.point ∧ A'.sectorLog = A.sectorLog ∧ A'.Matches M := by
  choose α hα hM using fun i => frequencies (M i) (h i)
  let e : Fin (s*r) ≃ Fin s × Fin r := finProdFinEquiv.symm
  let A' : Angles n s (s*r) :=
    ⟨A.axes, A.center, A.scale, A.scale_bound, fun a => (e a).1, fun a => α (e a).1 (e a).2,
      fun a => hα (e a).1 (e a).2⟩
  refine ⟨A', rfl, rfl, fun i => ⟨fun j => e.symm (i,j), ?_, ?_⟩⟩
  · intro j; simp [A']
  · simpa only [A', Equiv.apply_symm_apply] using hM i

/-- Scalar pole factors commute with the ordered matrix product. -/
def undo (M : Fin s → Mat r) (x : RealSpace N) (i : Fin s) : Mat r :=
  ((A.point (liftReal x) (A.radial i))⁻¹)^t • NormedSpace.exp (A.sectorLog x i • M i)

def factors (M : Fin s → Mat r) (x : RealSpace N) : Mat r :=
  (List.ofFn (A.undo t M x)).prod

theorem undo_output {M : Fin s → Mat r} (h : A.Matches M) (i : Fin s) (j k : Fin r) :
    (A.logChart G t).Output (fun (_ : RealSpace v) x => A.undo t M x i j k) (1+t+r) := by
  obtain ⟨β, hβ, hcov⟩ := h i
  obtain ⟨c, hc⟩ := expand_matrix (M i) (α := fun b => (A.frequency (β b) : ℂ)) hcov j k
  have hd (b a : Fin r) := ((A.monomial_output G t (v := v) (β b) a.val).scale (c b a)).mono
    (show 2+t+a.val ≤ 1+t+r by omega)
  have H := Output.sum Finset.univ fun b _ => Output.sum Finset.univ fun a _ => hd b a
  refine H.congr fun y x hx => ?_
  change (∑ b, ∑ a, c b a * A.monomial t x (β b) a.val) =
    ((A.point (liftReal x) (A.radial i))⁻¹)^t * NormedSpace.exp (A.sectorLog x i • M i) j k
  have he := hc (A.sectorLog x i)
  dsimp only at he
  rw [he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [monomial, hβ]
  ring

theorem factors_output {M : Fin s → Mat r} (h : A.Matches M) (j k : Fin r) :
    (A.logChart G t).Output (fun (_ : RealSpace v) x => A.factors t M x j k) (s*(1+t+r)) := by
  have hp (l : List (Fin s)) (j k : Fin r) : (A.logChart G t).Output
      (fun (_ : RealSpace v) x => (l.map (A.undo t M x)).prod j k) (l.length*(1+t+r)) := by
    induction l generalizing j with
    | nil => simpa using Output.const (v := v) (L := A.logChart G t) ((1 : Mat r) j k)
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.succ_mul, Matrix.mul_apply]
      apply Output.sum
      intro a _
      exact ((A.undo_output G t h i j a).mul (ih a)).mono (by omega)
  simpa [factors, Function.comp_def] using hp (List.ofFn (id : Fin s → Fin s)) j k

/-- Pair the reconstructed columns with a constant vector. The row
may already include polynomial factors for algebraic frame changes. -/
def pairing (M : Fin s → Mat r) (a : RealSpace v → RealSpace N → Fin r → ℂ)
    (c : Fin r → ℂ) (y : RealSpace v) (x : RealSpace N) : ℂ :=
  ∑ j, c j * ∑ k, a y x k * A.factors t M x k j

theorem pairing_output {M : Fin s → Mat r} (h : A.Matches M)
    {a : RealSpace v → RealSpace N → Fin r → ℂ} {e : ℕ}
    (ha : ∀ i, (A.logChart G t).Output (fun y x => a y x i) e) (c : Fin r → ℂ) :
    (A.logChart G t).Output (A.pairing t M a c) (e+s*(1+t+r)) := by
  unfold pairing
  apply Output.sum
  intro j _
  exact (Output.sum Finset.univ fun k _ => (ha k).mul (A.factors_output G t h k j)).scale (c j)

end Angles

end SharpPeriods.Boxes
