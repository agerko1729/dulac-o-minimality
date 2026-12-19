module

public import PeriodGeometry.Cartesian
public import PeriodGeometry.LocalCost
public import PeriodGeometry.Germs

@[expose] public section

/-!
# Cost on the regular locus of a complex chart

The input relation is expressed in Cartesian coordinates.
A single-valued horizontal germ may vary with extra sign labels.
There is no given polar parametrization or lifted fundamental
matrix in the hypotheses.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix SharpLN SharpLN.LN SharpPeriods.Exponential
open SharpPeriods.Boxes MvPolynomial

namespace SharpPeriods.Horizontal.Presentation

variable {n s l r m d B v h a b D : ℕ} {S : System n s r 16}
  (P : Presentation S l) (Q : SectorTests v n m l h a b)
  (H : ComplexSystem n m s d B 16)
  (V : RealSpace (a+(n+n)) → Vector r) (W : Set (RealSpace (a+(n+n))))

/-- The pairing is evaluated on the original square-system
section after applying the rows of the rectangular presentation. -/
def projection : Set (RealSpace v) :=
  {y | ∃ z ∈ regularDisc n s 1, Q.cartesian H y z ∈ W ∧
    ∀ i, eval (SectorTests.arguments H y z) (Q.left i) =
      ∑ k, eval (SectorTests.arguments H y z) (Q.row i k) *
        (P.rows z *ᵥ V (Q.cartesian H y z)) k}

theorem projection_eq :
    P.projection Q H V W = ⋃ i ∈ (Finset.univ : Finset (Grid.Index s)),
      P.graph Q.withChart (Grid.angle S.axes i) H V (Grid.restrict S.axes i W) := by
  ext y
  simp only [mem_iUnion,Finset.mem_univ,exists_true_left]
  constructor
  · rintro ⟨z,⟨hz,hr⟩,hw,hV⟩
    obtain ⟨i,hi⟩ := Grid.cover S.axes hr
    obtain ⟨x,hx,rfl⟩ := Grid.represents S.axes i hz hi
    refine ⟨i,x,hx,?_,?_⟩
    · rw [SectorTests.withChart_tests,Grid.restrict,mem_ofPred_eq,SectorTests.cartesian_join]
      exact ⟨hw,hz,hi⟩
    · rw [SectorTests.withChart_tests]
      exact hV
  · rintro ⟨i,x,hx,hw,hV⟩
    rw [SectorTests.withChart_tests,Grid.restrict,mem_ofPred_eq,SectorTests.cartesian_join] at hw
    rw [SectorTests.withChart_tests] at hV
    exact ⟨_,⟨hw.2.1,Grid.regular _ _ hw.2.2⟩,hw.1,hV⟩

def format (n m s l r d B a v : ℕ) :=
  SectorTests.horizontalFormat n m s l r d B 1 (a+(n+n)+1) v

def degree (n s l r B b a D : ℕ) :=
  8^s * SectorTests.branchDegree s l r B (b+1) (a+(n+n)) (D+n+s*2+2)

theorem projection_cost (hc : LeftCoefficients H P.left) (he : ∀ i, CircleSpectrum (S.monodromy i))
    (hw : FiberDescent.SignBudget id W D) (hv : S.Branch W Grid.join V) :
    Psi v (P.projection Q H V W) (format n m s l r d B a v) (degree n s l r B b a D) := by
  let part := fun i => P.graph Q.withChart (Grid.angle S.axes i) H V (Grid.restrict S.axes i W)
  let F := format n m s l r d B a v
  let E := SectorTests.branchDegree s l r B (b+1) (a+(n+n)) (D+n+s*2+2)
  have hpart (i) : Psi v (part i) F E := by
    refine P.graph_cost Q.withChart (Grid.angle S.axes i) H V _
      (fun w => Grid.lift i (Grid.join w)) hc he (Grid.restrict_budget _ _ hw) ?_ (hv.sector S i)
    intro y x hx _
    rw [SectorTests.join_tests,Grid.lift_point _ _ hx]
  rw [projection_eq]
  have hu := union_cost Finset.univ part _ (psi_arity (hpart (fun _ => 0))) (fun i _ => hpart i)
  simpa only [Finset.sum_const,Finset.card_univ,Grid.Index,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id,F,E,part,degree] using hu

end SharpPeriods.Horizontal.Presentation