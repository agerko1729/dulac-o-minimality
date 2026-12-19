module

public import PeriodSphere.Etale
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

@[expose] public section

/-!
# Finiteness over the open set where all denominators are units
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open scoped Classical

namespace Equations

open MvPolynomial

variable {R : Type} [CommRing R] {ι κ : Type} (e : κ → MvPolynomial ι R)

theorem adjoin : Algebra.adjoin R (Set.range (generator e)) = ⊤ := by
  rw [← aeval_range]
  have he : aeval (generator e) = Ideal.Quotient.mkₐ R (ideal e) := by
    ext i; rw [aeval_X]; rfl
  rw [he]
  exact top_unique (fun x _ => Ideal.Quotient.mkₐ_surjective R _ x)

theorem module_finite [Finite ι] (h : ∀ i, IsIntegral R (generator e i)) : Module.Finite R (Quot e) := by
  have hf := fg_adjoin_of_finite (Set.finite_range (generator e)) (fun _ ⟨i,he⟩ => he ▸ h i)
  rw [adjoin] at hf
  exact ⟨hf⟩

variable {q : ℕ} (d : Fin q → R)

theorem finite_extension (h : ∀ i, IsUnit (d i)) : Module.Finite R (Extension d) := by
  apply module_finite
  intro i
  obtain ⟨v,hv⟩ := (h i).exists_right_inv
  have hz := (diagonal_solution d (generator (diagonal d))).mp (generators (diagonal d)) i
  have he : generator (diagonal d) i ^ 2 = algebraMap R (Extension d) v := by
    calc
      _ = generator (diagonal d) i ^ 2 * algebraMap R (Extension d) (d i * v) := by rw [hv,map_one,mul_one]
      _ = _ := by rw [map_mul,← mul_assoc,hz,one_mul]
  exact IsIntegral.of_pow (by decide : 0 < 2) (he.symm ▸ isIntegral_algebraMap)

end Equations
end SharpPeriods.Sphere
