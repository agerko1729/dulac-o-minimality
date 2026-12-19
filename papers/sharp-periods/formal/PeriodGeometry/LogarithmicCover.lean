module

public import PeriodGeometry.ProjectiveCenter
public import PeriodGeometry.PrincipalAction

@[expose] public section

/-!
# Pullback of a logarithmic extension over a function field

Each sheet gives rational frame rows and a rational recovery
matrix. The connection in that frame is a sum of regular
matrix coefficients times logarithmic differentials of
regular parameters. A regular term `H df` can use the
coefficient `f H` of `d log f`.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix

namespace SharpPeriods.Lattice

variable {K L R : Type*} [Field K] [Field L] [CommRing R] [Algebra R L]
    {n m r : ℕ} (D : Calculus K (Fin n)) (A : Fin n → Matrix (Fin r) (Fin r) K)

structure Sheet (S : Subring K) where
  size : ℕ
  count : ℕ
  rows : Matrix (Fin size) (Fin r) K
  recover : Matrix (Fin r) (Fin size) K
  identity : recover * rows = 1
  param : Fin count → K
  valid : ∀ j, param j ≠ 0
  into : ∀ j, param j ∈ S
  coefficient : Fin count → Matrix (Fin size) (Fin size) K
  regular : ∀ j t q, coefficient j t q ∈ S
  equation : ∀ i a b, D.row A i (rows a) b =
    ∑ j, D.diff i (param j) / param j * (coefficient j * rows) a b

structure PullAction (E : Calculus L (Fin m)) (B : Fin m → Matrix (Fin r) (Fin r) L)
    (f : K →+* L) where
  speed : Fin m → Fin n → L
  derivative : ∀ i x, E.diff i (f x) = ∑ j, speed i j * f (D.diff j x)
  coefficients : ∀ i a b, B i a b = ∑ j, speed i j * f (A j a b)

variable {D A} {E : Calculus L (Fin m)} {B : Fin m → Matrix (Fin r) (Fin r) L}
    {f : K →+* L} (H : PullAction D A E B f)

theorem PullAction.row (i : Fin m) (x : Row K r) (b : Fin r) :
    E.row B i (f ∘ x) b = ∑ j, H.speed i j * f (D.row A j x b) := by
  change E.diff i (f (x b)) + (∑ t, f (x t) * B i t b) =
    ∑ j, H.speed i j * f (D.diff j (x b) + ∑ t, x t * A j t b)
  simp only [H.derivative,H.coefficients,map_add,map_sum,map_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

namespace Sheet

variable {S : Subring K} (F : Sheet D A S)

theorem spans : Submodule.span K (range fun i => F.rows i) = ⊤ := by
  apply top_unique
  intro x _
  have he : (x ᵥ* F.recover) ᵥ* F.rows = x := by rw [vecMul_vecMul,F.identity,vecMul_one]
  apply (Submodule.mem_span_range_iff_exists_fun K).mpr
  refine ⟨x ᵥ* F.recover,?_⟩
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact congrFun he j

include H in
theorem pulled (i : Fin m) (a : Fin F.size) (b : Fin r) :
    E.row B i (F.rows.map f a) b = ∑ j, E.diff i (f (F.param j)) / f (F.param j) *
      ((F.coefficient j).map f * F.rows.map f) a b := by
  change E.row B i (f ∘ F.rows a) b = _
  rw [H.row]
  simp only [F.equation,map_sum,map_mul,map_div₀,H.derivative,Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  rw [← Matrix.map_mul]
  change H.speed i t * (_ / _ * _) = _ * _ / _ * f ((F.coefficient j * F.rows) a b)
  ring

def pull {T : Subring L} (h : S ≤ T.comap f) : Sheet E B T where
  size := F.size
  count := F.count
  rows := F.rows.map f
  recover := F.recover.map f
  identity := by rw [← Matrix.map_mul,F.identity,Matrix.map_one _ (map_zero f) (map_one f)]
  param i := f (F.param i)
  valid i := (map_ne_zero f).mpr (F.valid i)
  into i := h (F.into i)
  coefficient i := (F.coefficient i).map f
  regular i a b := h (F.regular i a b)
  equation := F.pulled H

variable (G : Sheet E B (algebraMap R L).range)

def frame : LogFrame (R := R) E B where
  rank := G.size
  boundary := G.count
  param := G.param
  rows := G.rows
  spans := G.spans
  regular := 0
  residue := fun j a b => (G.regular j a b).choose
  pulls i a := by
    funext b
    have h (j t q) : algebraMap R L ((G.regular j t q).choose) = G.coefficient j t q :=
      (G.regular j t q).choose_spec
    rw [G.equation]
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Matrix.zero_apply,map_zero,zero_add,h,smul_eq_mul,
      Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]

end Sheet

variable {k : Type*} [CommRing k] (γ : k →+* K)

/-- A logarithmic extension on finitely many principal
opens of a projective function-field model. -/
structure ProjectiveExtension (D : Calculus K (Fin n)) (A : Fin n → Matrix (Fin r) (Fin r) K) where
  cover : ProjectiveCover γ
  frame : ∀ i, cover.homogeneous i ≠ 0 → ∀ j, cover.member i j ≠ 0 → Sheet D A (cover.chart i j)

variable {γ} (Y : ProjectiveExtension γ D A)

include H Y in
theorem ProjectiveExtension.lattice [IsDomain R] [IsFractionRing R L] [IsDiscreteValuationRing R]
    (hc : ∀ z, InRing R (f (γ z))) : Nonempty (LogFrame (R := R) E B) := by
  obtain ⟨i,hi,j,hj,ht⟩ := Y.cover.center f hc
  exact ⟨((Y.frame i hi j hj).pull H ht).frame⟩

end SharpPeriods.Lattice

end

/-!
## Logarithmic extension implies local regularization

The same rational logarithmic extension works on every
alteration window. Dominance embeds the original function
field in each rational germ field. Centering a discrete
valuation picks out a sheet of the extension, and the
chain rule gives the local lattice. The stable hull
supplies an actual rational model near the center.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.Lattice SharpPeriods.AlgebraicChart

namespace SharpPeriods.Horizontal.Principal

variable {n r : ℕ}

abbrev Logarithmic (P : CPoly n) (C : Ordinary.Numerators n r) :=
  ProjectiveExtension coefficients ordinary (rationalMatrix P C)

end SharpPeriods.Horizontal.Principal

namespace SharpPeriods.Alteration.Projective.Window

open Horizontal.Principal

variable {n r : ℕ} {P : CPoly n} (W : Window P) (D : W.V.Disc)
    (C : Ordinary.Numerators n r)

def pulls : PullAction ordinary (rationalMatrix P C) D.calculus (W.action D C) (W.up D) where
  speed := fun i t => D.calculus.diff i (W.π D t)
  derivative := W.chain D
  coefficients i a b := by
    simp only [action,rationalMatrix,map_div₀,up_pol]

theorem local_scalars (p : Ideal D.Ring) [p.IsPrime] (z : ℂ) :
    InRing (Localization.AtPrime p) (W.up D (coefficients z)) := by
  rw [up_C]
  exact (InRing.map (D.num z)).tower _

theorem boundary_lattices (Y : Logarithmic P C) : D.BoundaryLattices (W.action D C) :=
  fun p _ _ _ _ => Y.lattice (W.pulls D C) (W.local_scalars D p)

theorem regularization {B : Ordinary n r} (h : B.OnPrincipal P C)
    (Y : Logarithmic P C) (x : Space (n+W.a)) (hx : x ∈ W.V.part) :
    ∃ (U : Set (Space (n+W.a))) (hu : IsOpen U), x ∈ U ∧
      ∃ l, ∃ M : (W.V.cut U hu).Model B l, M.map = W.map := by
  obtain ⟨E,rfl⟩ := W.V.disc_exists hx
  exact W.local_model E C h (W.boundary_lattices E C Y)

end SharpPeriods.Alteration.Projective.Window