module

public import PeriodGeometry.Reduction
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.FiniteType

@[expose] public section

/-!
# Polynomial coordinates over a differential subring

One may choose a finitely generated coefficient ring
for any finite list of polynomials. The polynomial
chain rule holds with an arbitrary additive derivation
vanishing on the coefficient ring.
-/

noncomputable section

set_option autoImplicit false

open Set Function MvPolynomial

namespace SharpPeriods.Arithmetic

variable {R S T σ : Type*} [CommRing R] [CommRing S] [CommRing T]

def Generated (A : Subring R) := ∃ s : Finset R, Subring.closure (s : Set R) = A

theorem Generated.of_finite {s : Set R} (hs : s.Finite) : Generated (Subring.closure s) :=
  ⟨hs.toFinset,by rw [hs.coe_toFinset]⟩

theorem Generated.finiteType {A : Subring R} (h : Generated A) : Algebra.FiniteType ℤ A := by
  obtain ⟨s,rfl⟩ := h
  let B := subalgebraOfSubring (Subring.closure (s : Set R))
  have hb : B.FG := ⟨s,Algebra.adjoin_int _⟩
  exact B.fg_iff_finiteType.mp hb

theorem Generated.noetherian {A : Subring R} (h : Generated A) : IsNoetherianRing A := by
  let := h.finiteType
  exact Algebra.FiniteType.isNoetherianRing ℤ A

theorem choose_coefficients (s : Set (MvPolynomial σ R)) (hs : s.Finite) :
    ∃ A : Subring R, Generated A ∧ ∀ p ∈ s, ∃ q, MvPolynomial.map A.subtype q = p := by
  classical
  let a := ⋃ p ∈ s, (p.coeffs : Set R)
  have ha : a.Finite := hs.biUnion (fun p _ => p.coeffs.finite_toSet)
  let A := Subring.closure a
  refine ⟨A,Generated.of_finite ha,fun p hp => mem_range_map_iff_coeffs_subset.mpr ?_⟩
  intro x hx
  have hh : x ∈ A := Subring.subset_closure (mem_iUnion₂.mpr ⟨p,hp,hx⟩)
  exact ⟨⟨x,hh⟩,rfl⟩

theorem eval_inside (f : MvPolynomial σ R →+* S) (A : Subring S)
    (hc : ∀ k, f (C k) ∈ A) (hx : ∀ j, f (X j) ∈ A) (p : MvPolynomial σ R) : f p ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C c => exact hc c
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact A.mul_mem hp (hx i)

end SharpPeriods.Arithmetic

namespace SharpPeriods.Lattice.RingDerivative

variable {R S σ : Type*} [CommRing R] [CommRing S] (D : RingDerivative R)

theorem closure_stable (s : Set R) (h : MapsTo D.op s (Subring.closure s)) :
    MapsTo D.op (Subring.closure s) (Subring.closure s) := by
  intro x hx
  let B := Subring.closure s
  change x ∈ B at hx
  induction hx using Subring.closure_induction with
  | mem _ hx => exact h hx
  | zero => rw [map_zero]; exact B.zero_mem
  | one => rw [D.one]; exact B.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact B.neg_mem hx
  | mul x y hx hy hu hv => rw [D.product]; exact B.add_mem (B.mul_mem hu hy) (B.mul_mem hx hv)

def fixed : Subring R where
  carrier := {x | D.op x = 0}
  zero_mem' := map_zero _
  one_mem' := D.one
  add_mem' ha hb := by change D.op _ = 0; rw [map_add,ha,hb,add_zero]
  neg_mem' ha := by change D.op _ = 0; rw [map_neg,ha,neg_zero]
  mul_mem' ha hb := by change D.op _ = 0; rw [D.product,ha,hb,zero_mul,mul_zero,add_zero]

theorem inverse {x y : R} (h : x*y = 1) : D.op y = -(y*y*D.op x) := by
  have he := congrArg D.op h
  rw [D.product,D.one] at he
  linear_combination y*he-D.op y*h

theorem fixed_inv {x y : R} (hx : x ∈ D.fixed) (h : x*y = 1) : y ∈ D.fixed := by
  change D.op y = 0
  rw [D.inverse h,hx,mul_zero,neg_zero]

theorem chain [Fintype σ] (f : MvPolynomial σ S →+* R) (hc : ∀ k, D.op (f (C k)) = 0)
    (p : MvPolynomial σ S) :
    D.op (f p) = ∑ j, f (pderiv j p) * D.op (f (X j)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hc c
  | add p q hp hq => simp only [map_add,add_mul,Finset.sum_add_distrib,hp,hq]
  | mul_X p k hp =>
    have he : ∑ j, f (pderiv j (X k)) * D.op (f (X j)) = D.op (f (X k)) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [pderiv_X_of_ne hj.symm]
      · simp
    simp only [map_mul,D.product,hp,pderiv_mul,map_add]
    rw [← he,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

end SharpPeriods.Lattice.RingDerivative