module

public import PeriodGeometry.Lifted
public import PeriodGeometry.Quasi

@[expose] public section

/-!
# Rectangular presentations of a regular singular connection

The square flat system can have poles. Its regularized rows are
specified by a matrix on the punctured polydisc and an identity
intertwining the two equations. No flatness hypothesis is made
on the larger ambient system.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix SharpLN.LN SharpPeriods.Exponential
open SharpPeriods.Boxes SharpPeriods.Boxes.Cover

namespace SharpPeriods.Horizontal

variable {n s l r : ℕ} {R : ℝ}

/-- The rows of the presentation can include the original
frame, or any functions needed to pair with a section. -/
structure Presentation (S : System n s r R) (l : ℕ) where
  rows : Space n → Rect l r
  analytic : ∀ z ∈ regularDisc n s R, ∀ a b, AnalyticAt ℂ (fun x => rows x a b) z
  left : Fin n → Space n → Mat l
  compatible : ∀ z ∈ regularDisc n s R, ∀ j,
    md s j rows z + rows z * S.left j z = left j z * rows z

namespace Presentation

variable {S : System n s r R} (P : Presentation S l)

def value (w : Space n) := P.rows (proj s w) * S.normalized w

theorem value_analytic (w : Space n) (hw : w ∈ domain n s R) (a : Fin l) (b : Fin r) :
    AnalyticAt ℂ (fun y => P.value y a b) w := by
  simp only [value,Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    ((P.analytic _ ⟨hw,proj_regular _ _⟩ _ _).comp (Cover.proj_analytic s w)).mul
      (S.normalized_spec.1 k b w hw)

theorem equation (w : Space n) (hw : w ∈ domain n s R) (j : Fin n) (a : Fin l) (b : Fin r) :
    HasDerivAt (fun u => P.value (Function.update w j u) a b)
      ((P.left j (proj s w) * P.value w) a b) (w j) := by
  have hz : proj s w ∈ regularDisc n s R := ⟨hw,proj_regular s w⟩
  have hd (k : Fin r) := (proj_deriv (P.analytic _ hz a k).differentiableAt j).mul
    (slice_deriv (S.normalized_spec.1 k b w hw).differentiableAt j)
  have hh := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hd k
  simp only [Function.update_eq_self, Finset.sum_add_distrib] at hh
  have he : md s j P.rows (proj s w) * S.normalized w + P.rows (proj s w) * dm j S.normalized w =
      P.left j (proj s w) * P.value w := by
    rw [S.normalized_spec.2.1 w hw, ← Matrix.mul_assoc, ← Matrix.add_mul]
    change (md s j P.rows (proj s w) + P.rows (proj s w) * S.left j (proj s w)) * S.normalized w = _
    rw [P.compatible _ hz,Matrix.mul_assoc]
    rfl
  rw [← he]
  exact hh

def solution : MonodromySolution n s l r R where
  axes := S.axes
  left := P.left
  monodromy := S.monodromy
  value := P.value
  analytic := P.value_analytic
  eqn := fun w hw j a b => (P.equation w hw j a b).deriv
  generator := fun w hw i => by
    simp only [value,proj_circuit,S.generator w hw i,Matrix.mul_assoc]

/-- A system already in logarithmic form needs no enlargement. -/
def identity (S : System n s r R) : Presentation S r where
  rows := fun _ => 1
  analytic _ _ _ _ := analyticAt_const
  left := S.left
  compatible z _ j := by
    have hz : md s j (fun _ => (1 : Mat r)) z = 0 := by ext; simp [md,mixed]
    rw [hz,zero_add,Matrix.one_mul,Matrix.mul_one]

theorem identity_value (S : System n s r R) (w : Space n) :
    (identity S).value w = S.normalized w := Matrix.one_mul _

theorem section_representation {X : Space n → Vector r} (hX : Section (domain n s R) S.lifted X)
    {w : Space n} (hw : w ∈ domain n s R) :
    P.rows (proj s w) *ᵥ X w = P.value w *ᵥ X 0 := by
  rw [S.connection.represent S.normalized_spec hX w hw, mulVec_mulVec]
  rfl

end Presentation

variable {d m B v q b a h F D : ℕ} {S : System n s r 16}

/-- The only monodromy input is the unit-circle spectral condition
for the canonical normalized solution of the square system. -/
theorem Presentation.cost (P : Presentation S l) (Q : SectorTests v n m l h a b)
    (A : Angles n s q) (H : ComplexSystem n m s d B 16) (c : Fin r → ℂ) (W : Set (RealSpace a))
    (hc : LeftCoefficients H P.left) (he : ∀ i, CircleSpectrum (S.monodromy i)) (hw : Psi a W F D) :
    Psi v (Q.continued A P.solution H c W) (SectorTests.horizontalFormat n m s l r d B 1 F v)
      (SectorTests.horizontalDegree s l r B 1 b D) :=
  Q.continued_cost A P.solution H c W hc S.commute he hw

end SharpPeriods.Horizontal