module

public import PeriodGeometry.Covariant

@[expose] public section

/-!
# Clearing the logarithmic gauge identity

Write the action as a numerator divided by a common
denominator. The rectangular rows have denominator
its (r-1)-st power. After multiplication the gauge
equation is an identity in the coordinate ring itself,
ready for evaluation at complex points.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix

namespace SharpPeriods.Lattice

variable {R ι : Type*} [CommRing R] {r : ℕ}

structure RingFrame (δ : ι → R → R) (c : R) (A : ι → Matrix (Fin r) (Fin r) R) where
  extra : ℕ
  rows : Matrix (Fin (r+extra)) (Fin r) R
  left : ι → Matrix (Fin (r+extra)) (Fin (r+extra)) R
  identity : ∀ i j : Fin r, rows (i.castAdd extra) j = if i = j then c^(r-1) else 0
  equation : ∀ i a k, let u := c^(r-1)
    c*(δ i (rows a k)*u - rows a k * δ i u) +
      u * (∑ b, rows a b * A i b k) = c*u * (∑ b, left i a b * rows b k)

variable [IsDomain R]

def rationalMatrix (c : R) (A : ι → Matrix (Fin r) (Fin r) R) (i : ι) :
    Matrix (Fin r) (Fin r) (FractionRing R) :=
  fun a b => algebraMap R (FractionRing R) (A i a b) / algebraMap R (FractionRing R) c

theorem rationalMatrix_eq {c : R} (hc : c ≠ 0) (A : ι → Matrix (Fin r) (Fin r) R) (i a b) :
    algebraMap R (FractionRing R) (A i a b) = algebraMap R (FractionRing R) c * rationalMatrix c A i a b :=
  (mul_div_cancel₀ _ (IsFractionRing.to_map_eq_zero_iff.not.mpr hc)).symm

theorem rationalMatrix_cleared {c : R} (hc : c ≠ 0) (A : ι → Matrix (Fin r) (Fin r) R) :
    Calculus.Cleared (R := R) (rationalMatrix c A) (algebraMap R (FractionRing R) c) :=
  fun i a b => ⟨A i a b,rationalMatrix_eq hc A i a b⟩

namespace Calculus

variable (D : Calculus (FractionRing R) ι) (hD : D.Regular R)
  (A : ι → Matrix (Fin r) (Fin r) R) {c : R}

theorem frame_of_gauge (hc : c ≠ 0) {M : Submodule R (Row (FractionRing R) r)}
    (G : Gauge (D.rowOps (rationalMatrix c A) hD) M)
    (hG : ∀ i, G.rows i ∈ cleared R (algebraMap R (FractionRing R) (c^(r-1)))) :
    Nonempty (RingFrame (D.base hD) c A) := by
  let F := FractionRing R
  let f := algebraMap R F
  let u := c^(r-1)
  have hb : ∀ a k, ∃ b, f b = f u * G.rows a k := hG
  choose B hB using hb
  refine ⟨⟨G.extra,B,G.left,?_,?_⟩⟩
  · intro i j
    apply IsFractionRing.injective R F
    change f (B _ _) = f (if i = j then u else 0)
    rw [hB,G.identity,Pi.single_apply]
    by_cases e : i = j
    · simp [e]
    · simp [e,Ne.symm e]
  · intro i a k
    have he := congrFun (G.equation i a) k
    change D.diff i (G.rows a k) + (∑ b, G.rows a b * rationalMatrix c A i b k) =
      (∑ b, G.left i a b • G.rows b) k at he
    simp only [Finset.sum_apply,Pi.smul_apply] at he
    simp only [Algebra.smul_def] at he
    have hd := congrArg (D.diff i) (hB a k)
    change D.diff i (algebraMap R F (B a k)) = _ at hd
    rw [← D.base_eq hD,D.product] at hd
    have h₁ : f (∑ b, B a b * A i b k) =
        f u * f c * (∑ b, G.rows a b * rationalMatrix c A i b k) := by
      rw [map_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [map_mul,hB,show f (A i b k) = f c * rationalMatrix c A i b k from rationalMatrix_eq hc A i b k]
      ring
    have h₂ : f (∑ b, G.left i a b * B b k) = f u * (∑ b, f (G.left i a b) * G.rows b k) := by
      rw [map_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [map_mul,hB,mul_left_comm]
    apply IsFractionRing.injective R F
    change f (c*(D.base hD i (B a k)*u - B a k * D.base hD i u) +
      u * (∑ b, B a b * A i b k)) = f (c*u * (∑ b, G.left i a b * B b k))
    simp only [map_add,map_sub,map_mul,h₁,h₂,hB]
    change f (D.base hD i (B a k)) = _ at hd
    rw [hd,show f (D.base hD i u) = D.diff i (f u) from D.base_eq ..]
    change _ = ∑ b, f (G.left i a b) * G.rows b k at he
    rw [← he]
    ring

theorem ring_frame [IsNoetherianRing R] [IsIntegrallyClosed R]
    (hc : c ≠ 0) (hp : D.Places (rationalMatrix c A) hD) :
    Nonempty (RingFrame (D.base hD) c A) := by
  obtain ⟨G,hG⟩ := D.rational_gauge (rationalMatrix c A) hD hp hc (rationalMatrix_cleared hc A)
  exact D.frame_of_gauge hD A hc G hG

end Calculus

end SharpPeriods.Lattice