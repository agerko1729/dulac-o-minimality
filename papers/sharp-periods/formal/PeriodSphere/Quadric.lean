module

public import PeriodSphere.Infinitesimal

@[expose] public section

/-!
# Smoothness of the affine quadric over rings with two invertible
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open scoped Classical

namespace Equations

open MvPolynomial

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {n q : ℕ}

def sphereRel (R : Type) [CommRing R] (n : ℕ) (_ : Unit) : MvPolynomial (Fin (n+1)) R :=
  (∑ i, X i ^ 2) - 1

abbrev Quadric (R : Type) [CommRing R] (n : ℕ) := Quot (sphereRel R n)

theorem sphere_solution (x : Fin (n+1) → S) :
    Solves (sphereRel R n) x ↔ ∑ i, x i ^ 2 = 1 := by
  simp [Solves,sphereRel,sub_eq_zero]

variable {c : R} (hc : 2*c = 1)

include hc

omit [Algebra R S] in
theorem map_half (f : R →+* S) : 2*f c = 1 := by
  simpa only [map_mul,map_ofNat,map_one] using congrArg f hc

theorem sphere_lifts (n : ℕ) : Lifts (sphereRel R n) := by
  intro S _ _ I hI x hx
  choose y hy using fun i => Ideal.Quotient.mk_surjective (x i)
  have hd : Ideal.Quotient.mk I (∑ i, y i^2) = 1 := by
    simpa only [map_sum,map_pow,hy] using (sphere_solution x).mp hx
  obtain ⟨u,hu,he⟩ := normalize I hI (map_half hc (algebraMap R S)) hd
  refine ⟨fun i => u*y i,(sphere_solution _).mpr ?_,fun i => ?_⟩
  · simpa only [mul_pow,← Finset.mul_sum] using he
  rw [map_mul,hu,hy,one_mul]

theorem smooth_sphere (n : ℕ) : Algebra.Smooth R (Quadric R n) :=
  ⟨smooth_lift _ (sphere_lifts hc n),finite _⟩

end Equations
end SharpPeriods.Sphere
