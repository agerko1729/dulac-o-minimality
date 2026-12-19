module

public import PeriodSphere.Etale

@[expose] public section

/-!
# The universal property of the sphere and cover coordinate rings
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open scoped Classical

namespace Equations

open MvPolynomial

variable {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (e : κ → MvPolynomial ι R)

theorem ring_unique {f g : Quot e →+* S}
    (hR : f.comp (algebraMap R (Quot e)) = g.comp (algebraMap R (Quot e)))
    (h : ∀ i, f (generator e i) = g (generator e i)) : f = g := by
  let _ : Algebra R S := (f.comp (algebraMap R (Quot e))).toAlgebra
  let F : Quot e →ₐ[R] S := ⟨f,fun _ => rfl⟩
  let G : Quot e →ₐ[R] S := ⟨g,fun x => DFunLike.congr_fun hR.symm x⟩
  exact congrArg AlgHom.toRingHom (unique e (f := F) (g := G) h)

theorem ring_exists (g : R →+* S) (x : ι → S) (h : ∀ k, eval₂ g x (e k) = 0) :
    ∃ f : Quot e →+* S, f.comp (algebraMap R (Quot e)) = g ∧ ∀ i, f (generator e i) = x i := by
  let _ : Algebra R S := g.toAlgebra
  have hx : Solves e x := h
  let f := extend e x hx
  exact ⟨f.toRingHom,RingHom.ext (fun i => f.commutes i),extend_gen e x hx⟩

theorem sphere_exists {n : ℕ} (g : R →+* S) {y : Fin (n+1) → S} (hy : ∑ i, y i^2 = 1) :
    ∃ f : Quadric R n →+* S, f.comp (algebraMap R (Quadric R n)) = g ∧
      ∀ i, f (generator (sphereRel R n) i) = y i := by
  let _ : Algebra R S := g.toAlgebra
  exact ring_exists (sphereRel R n) g y ((sphere_solution y).mpr hy)

theorem extension_exists {q : ℕ} (d : Fin q → R) (g : R →+* S) {z : Fin q → S}
    (hz : ∀ j, z j^2 * g (d j) = 1) :
    ∃ f : Extension d →+* S, f.comp (algebraMap R (Extension d)) = g ∧
      ∀ j, f (generator (diagonal d) j) = z j := by
  let _ : Algebra R S := g.toAlgebra
  exact ring_exists (diagonal d) g z ((diagonal_solution d z).mpr hz)

end Equations
end SharpPeriods.Sphere
