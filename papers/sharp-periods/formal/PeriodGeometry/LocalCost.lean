module

public import PeriodGeometry.Extension
public import PeriodGeometry.Local
public import PeriodGeometry.Components

@[expose] public section

/-!
# Projected graphs of horizontal pairings

The test variables may include the Cartesian coordinates of the
sector and any original parameters. A local horizontal section
on their sign domain determines the value. Its coordinates in
the fundamental solution are allowed to differ across components.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix SharpLN SharpLN.LN SharpPeriods.Exponential
open SharpPeriods.Boxes SharpPeriods.Boxes.Cover MvPolynomial

namespace SharpPeriods.Horizontal.Presentation

variable {n s l r m d B v q h a b D : ℕ} {S : System n s r 16}
  (P : Presentation S l) (Q : SectorTests v n m l h a b)
  (A : Angles n s q) (H : ComplexSystem n m s d B 16)
  (V : RealSpace a → Vector r) (W : Set (RealSpace a))

def graph : Set (RealSpace v) :=
  {y | ∃ x ∈ realBox (n+n) s, Q.tests A H y x ∈ W ∧
    ∀ i, eval (A.parameters H.inner y x) (Q.left i) =
      ∑ k, eval (A.parameters H.inner y x) (Q.row i k) *
        (P.rows (A.point (liftReal x)) *ᵥ V (Q.tests A H y x)) k}

theorem graph_eq (w : RealSpace a → Space n)
    (hl : ∀ y x, x ∈ realBox (n+n) s → Q.tests A H y x ∈ W →
      w (Q.tests A H y x) = A.logPoint x) :
    P.graph Q A H V W = Q.varying A P.solution H (S.coefficient w V) W := by
  have he y x (hx : x ∈ realBox (n+n) s) (hy : Q.tests A H y x ∈ W) (i : Fin h) :
      (∑ k, eval (A.parameters H.inner y x) (Q.row i k) *
        (P.rows (A.point (liftReal x)) *ᵥ V (Q.tests A H y x)) k) =
      ∑ j, S.coefficient w V (Q.tests A H y x) j *
        ∑ k, eval (A.parameters H.inner y x) (Q.row i k) * P.solution.value (A.logPoint x) k j := by
    have hw : w (Q.tests A H y x) ∈ domain n s 16 := by
      rw [hl _ _ hx hy]
      exact A.logPoint_mem hx
    have hi := S.coefficient_apply w V hw
    rw [hl _ _ hx hy] at hi
    have hmul : P.rows (A.point (liftReal x)) *ᵥ V (Q.tests A H y x) =
        P.solution.value (A.logPoint x) *ᵥ S.coefficient w V (Q.tests A H y x) := by
      rw [← hi, mulVec_mulVec]
      simp only [solution,value,A.proj_logPoint hx]
    rw [hmul]
    simp only [mulVec,dotProduct,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  ext y
  constructor
  · rintro ⟨x,hx,hW,h⟩
    exact ⟨x,hx,hW,fun i => (h i).trans (he y x hx hW i)⟩
  · rintro ⟨x,hx,hW,h⟩
    exact ⟨x,hx,hW,fun i => (h i).trans (he y x hx hW i).symm⟩

/-- The estimate assumes a flat square connection, its
rectangular presentation and horizontal germs. All analytic
realization and cycle constants are constructed. -/
theorem graph_cost (w : RealSpace a → Space n) (hc : LeftCoefficients H P.left)
    (he : ∀ i, CircleSpectrum (S.monodromy i)) (hw : FiberDescent.SignBudget id W D)
    (hl : ∀ y x, x ∈ realBox (n+n) s → Q.tests A H y x ∈ W →
      w (Q.tests A H y x) = A.logPoint x)
    (hv : S.LocalSection W w V) :
    Psi v (P.graph Q A H V W) (SectorTests.horizontalFormat n m s l r d B 1 (a+1) v)
      (SectorTests.branchDegree s l r B b a D) := by
  rw [graph_eq P Q A H V W w hl]
  exact Q.varying_cost A P.solution H hc S.commute he hw (S.coefficient_constant W w V hv)

end SharpPeriods.Horizontal.Presentation