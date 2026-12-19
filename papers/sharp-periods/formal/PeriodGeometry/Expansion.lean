module

public import PeriodGeometry.MatrixExp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A polynomial–exponential expansion of every matrix entry

If the spectrum of the matrix is contained in a supplied list
of frequencies, each entry is a sum over that list. The order of
each polynomial is strictly less than the matrix size. There are
no hypotheses of semisimplicity or commutativity.
-/

noncomputable section

set_option autoImplicit false

open Matrix Module

namespace SharpPeriods.Exponential

variable {r q : ℕ} {α : Fin q → ℂ}

/-- A fixed set of slots also covers smaller Jordan blocks and
repeated or unused frequencies. -/
def Expanded (r : ℕ) (α : Fin q → ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ c : Fin q → Fin r → ℂ, ∀ u,
    f u = ∑ j, ∑ b, c j b * (Complex.exp (α j*u) * u^b.val)

namespace Expanded

theorem zero : Expanded r α (fun _ => 0) := ⟨fun _ _ => 0, by simp⟩

theorem add {f g : ℂ → ℂ} (hf : Expanded r α f) (hg : Expanded r α g) :
    Expanded r α (fun u => f u + g u) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨d,hd⟩ := hg
  exact ⟨fun i j => c i j + d i j, by simp [hc, hd, add_mul, Finset.sum_add_distrib]⟩

theorem single (j : Fin q) (d : Fin r → ℂ) :
    Expanded r α (fun u => ∑ b, d b * (Complex.exp (α j*u) * u^b.val)) := by
  refine ⟨fun a b => if a = j then d b else 0, fun u => ?_⟩
  rw [Finset.sum_eq_single j]
  · simp
  · intro a _ ha; simp [ha]
  · simp

end Expanded

theorem expand_vector (M : Mat r)
    (hfreq : ∀ a, (endo M).HasEigenvalue a → ∃ j, α j = a)
    (v : Fin r → ℂ) (i : Fin r) :
    Expanded r α (fun u => (NormedSpace.exp (u • M) *ᵥ v) i) := by
  have h : v ∈ ⨆ a, (endo M).maxGenEigenspace a := by
    rw [End.iSup_maxGenEigenspace_eq_top]; trivial
  let P := fun w => Expanded r α (fun u => (NormedSpace.exp (u • M) *ᵥ w) i)
  have h0 : P 0 := by simpa [P] using Expanded.zero (r := r) (α := α)
  refine Submodule.iSup_induction _ (motive := P) h ?_ h0 ?_
  · intro a w hw
    by_cases hz : w = 0
    · rwa [hz]
    obtain ⟨j,hj⟩ := hfreq a (eigenvalue_of_ne_zero hw hz)
    let d (b : Fin r) := (b.val.factorial : ℂ)⁻¹ * ((M - a • 1)^b.val *ᵥ w) i
    have he (u : ℂ) : (NormedSpace.exp (u • M) *ᵥ w) i =
        ∑ b, d b * (Complex.exp (α j*u) * u^b.val) := by
      rw [exp_on_eigenspace hw, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum,
        ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro b _
      simp only [d, hj, Pi.smul_apply, smul_eq_mul]
      ring
    unfold P
    simp only [he]
    exact Expanded.single j d
  · intro x y hx hy
    unfold P at *
    simpa only [Matrix.mulVec_add, Pi.add_apply] using hx.add hy

/-- The coefficients are constant in `u` and may depend on the
matrix. Their sizes do not enter the degree of the expansion. -/
theorem expand_matrix (M : Mat r)
    (hfreq : ∀ a, (endo M).HasEigenvalue a → ∃ j, α j = a)
    (i j : Fin r) : Expanded r α (fun u => NormedSpace.exp (u • M) i j) := by
  simpa only [mulVec_single_one, col_apply] using expand_vector M hfreq (Pi.single j 1) i

end SharpPeriods.Exponential
