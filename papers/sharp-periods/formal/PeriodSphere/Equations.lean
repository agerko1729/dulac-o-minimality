module

public import Mathlib.RingTheory.Etale.Basic

@[expose] public section

/-!
# Polynomial presentations and their solutions in arbitrary algebras
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open scoped Classical

namespace Equations

open MvPolynomial

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {ι κ : Type}
  (e : κ → MvPolynomial ι R)

def ideal := Ideal.span (Set.range e)
abbrev Quot := MvPolynomial ι R ⧸ ideal e
def generator (i : ι) : Quot e := Ideal.Quotient.mk _ (X i)

def Solves (x : ι → S) := ∀ k, aeval x (e k) = 0

theorem finite [Finite ι] [Finite κ] : Algebra.FinitePresentation R (Quot e) :=
  Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range e))

theorem vanish {x : ι → S} (hx : Solves e x) : ∀ v ∈ ideal e, aeval x v = 0 := by
  have he : ideal e ≤ RingHom.ker (aeval x : MvPolynomial ι R →ₐ[R] S).toRingHom :=
    Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hx i)
  exact fun _ hv => he hv

def extend (x : ι → S) (hx : Solves e x) : Quot e →ₐ[R] S :=
  Ideal.Quotient.liftₐ _ (aeval x) (vanish e hx)

@[simp] theorem extend_gen (x : ι → S) (hx : Solves e x) (i : ι) :
    extend e x hx (generator e i) = x i := by
  change aeval x (X i) = x i
  exact aeval_X _ _

theorem unique {f g : Quot e →ₐ[R] S} (h : ∀ i, f (generator e i) = g (generator e i)) : f = g := by
  have he : f.comp (Ideal.Quotient.mkₐ R (ideal e)) = g.comp (Ideal.Quotient.mkₐ R (ideal e)) := by
    ext i
    exact h i
  ext x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun he y

theorem solves (f : Quot e →ₐ[R] S) : Solves e (fun i => f (generator e i)) := by
  have he : aeval (fun i => f (generator e i)) = f.comp (Ideal.Quotient.mkₐ R (ideal e)) := by
    ext i
    rw [aeval_X]
    rfl
  intro k
  rw [he,AlgHom.comp_apply]
  have hz : Ideal.Quotient.mkₐ R (ideal e) (e k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k,rfl⟩)
  rw [hz,map_zero]

theorem generators : Solves e (generator e) := solves e (AlgHom.id R _)

end Equations
end SharpPeriods.Sphere
