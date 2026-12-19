module

public import PeriodSphere.Equations
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Solving quadratic relations over square-zero extensions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open scoped Classical

namespace Equations

variable {R : Type} [CommRing R] {ι κ : Type} (e : κ → MvPolynomial ι R)

def Lifts := ∀ (S : Type) [CommRing S] [Algebra R S] (I : Ideal S), I^2 = ⊥ →
  ∀ x : ι → S ⧸ I, Solves e x → ∃ y : ι → S, Solves e y ∧ ∀ i, Ideal.Quotient.mk I (y i) = x i

def Separates := ∀ (S : Type) [CommRing S] [Algebra R S] (I : Ideal S), I^2 = ⊥ →
  ∀ y z : ι → S, Solves e y → Solves e z → (∀ i, Ideal.Quotient.mk I (y i) = Ideal.Quotient.mk I (z i)) → y = z

theorem smooth_lift (h : Lifts e) : Algebra.FormallySmooth R (Quot e) := by
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro S _ _ I hI f
  obtain ⟨y,hy,he⟩ := h S I hI _ (solves e f)
  refine ⟨extend e y hy,unique e (fun i => ?_)⟩
  rw [AlgHom.comp_apply,extend_gen]
  exact he i

theorem etale_lift (h : Lifts e) (h' : Separates e) : Algebra.FormallyEtale R (Quot e) := by
  apply Algebra.FormallyEtale.iff_comp_bijective.mpr
  intro S _ _ I hI
  refine ⟨fun f g he => ?_,Algebra.FormallySmooth.iff_comp_surjective.mp (smooth_lift e h) I hI⟩
  have hx := h' S I hI _ _ (solves e f) (solves e g) (fun i => DFunLike.congr_fun he (generator e i))
  exact unique e (congrFun hx)

variable {S : Type} [CommRing S] (I : Ideal S)

theorem nilpotent (hI : I^2 = ⊥) {x : S} (hx : Ideal.Quotient.mk I x = 0) : x^2 = 0 := by
  have hd := Ideal.Quotient.eq_zero_iff_mem.mp hx
  have he : x^2 ∈ I^2 := by rw [pow_two,pow_two]; exact Ideal.mul_mem_mul hd hd
  rw [hI] at he
  exact he

/-- One correction suffices in a square-zero extension. -/
theorem normalize (hI : I^2 = ⊥) {c d : S} (hc : 2*c = 1) (hd : Ideal.Quotient.mk I d = 1) :
    ∃ u : S, Ideal.Quotient.mk I u = 1 ∧ u^2*d = 1 := by
  have hx := nilpotent I hI (x := d-1) (by simp [hd])
  refine ⟨1-c*(d-1),by simp [hd],?_⟩
  linear_combination (c^2*d-2*c)*hx - (d-1)*hc

theorem unique_root (hI : I^2 = ⊥) {c d x y : S} (hc : 2*c = 1) (hx : x^2*d = 1) (hy : y^2*d = 1)
    (he : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y) : x = y := by
  have hh := nilpotent I hI (x := x-y) (by simp [he])
  have hz : 2*y*(x-y)*d = 0 := by linear_combination hx - hy - d*hh
  linear_combination c*y*hz - 2*c*(x-y)*hy - (x-y)*hc

end Equations
end SharpPeriods.Sphere
