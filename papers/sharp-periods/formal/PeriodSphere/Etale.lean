module

public import PeriodSphere.Quadric

@[expose] public section

/-!
# Etaleness of the simultaneous inverse-square-root cover
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open scoped Classical

namespace Equations

open MvPolynomial

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {q : ℕ} (d : Fin q → R)

def diagonal (i : Fin q) : MvPolynomial (Fin q) R := X i ^ 2 * C (d i) - 1

abbrev Extension := Quot (diagonal d)

theorem diagonal_solution (x : Fin q → S) :
    Solves (diagonal d) x ↔ ∀ i, x i ^ 2 * algebraMap R S (d i) = 1 := by
  simp [Solves,diagonal,sub_eq_zero]

variable {c : R} (hc : 2*c = 1)

include hc

theorem diagonal_lifts : Lifts (diagonal d) := by
  intro S _ _ I hI x hx
  choose y hy using fun i => Ideal.Quotient.mk_surjective (x i)
  have hd (i : Fin q) : Ideal.Quotient.mk I (y i ^ 2 * algebraMap R S (d i)) = 1 := by
    rw [map_mul,map_pow,hy,Ideal.Quotient.mk_algebraMap]
    exact (diagonal_solution d x).mp hx i
  choose u hu he using fun i => normalize I hI (map_half hc (algebraMap R S)) (hd i)
  refine ⟨fun i => u i*y i,(diagonal_solution d _).mpr (fun i => ?_),fun i => ?_⟩
  · rw [mul_pow,mul_assoc,he]
  rw [map_mul,hu,hy,one_mul]

theorem separates : Separates (diagonal d) := by
  intro S _ _ I hI y z hy hz he
  funext i
  exact unique_root I hI (map_half hc (algebraMap R S)) ((diagonal_solution d y).mp hy i)
    ((diagonal_solution d z).mp hz i) (he i)

/-- The simultaneous inverse-square-root extension is étale.
This holds before restricting to the open set where it is finite. -/
theorem etale : Algebra.Etale R (Extension d) :=
  ⟨etale_lift _ (diagonal_lifts d hc) (separates d hc),finite _⟩

end Equations
end SharpPeriods.Sphere
