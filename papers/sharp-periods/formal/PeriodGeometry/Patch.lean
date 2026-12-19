module

public import PeriodGeometry.Pairing
public import PeriodGeometry.RealPull

@[expose] public section

/-!
# A logarithmic patch for the graph of a real solution

A semialgebraic relation selects parameter lifts to the chart.
It can have multiple points over every parameter. Constant
linear combinations of the presentation rows recover the original
frame, as happens when the first rows are the identity.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix SharpLN SharpLN.LN SharpLN.Formula SharpPeriods.Exponential
open SharpPeriods.Boxes

namespace SharpPeriods.Horizontal

variable {k r j v b : ℕ} (B : Ordinary j r)
  (U : Set (RealSpace k)) (φ : RealSpace k → Space j)

structure Patch where
  n : ℕ
  s : ℕ
  l : ℕ
  m : ℕ
  d : ℕ
  L : ℕ
  D : ℕ
  chart : B.Chart n s 16
  rows : Presentation chart.system l
  recover : Rect r l
  identity : ∀ z ∈ regularDisc n s 1, recover * rows.rows z = 1
  coefficients : ComplexSystem n m s d L 16
  left : LeftCoefficients coefficients rows.left
  circle : ∀ i, CircleSpectrum (chart.system.monodromy i)
  relation : Set (RealSpace (k+(n+n)))
  signs : FiberDescent.SignBudget id relation D
  maps : ∀ x z, z ∈ regularDisc n s 1 → Fin.append x (Grid.split z) ∈ relation →
    x ∈ U ∧ φ x = chart.map z

namespace Patch

variable {B U φ} (P : Patch B U φ)

def source : Set (RealSpace k) :=
  {x | ∃ z ∈ regularDisc P.n P.s 1, Fin.append x (Grid.split z) ∈ P.relation}

theorem source_sub : P.source ⊆ U := by
  rintro x ⟨z,hz,hx⟩
  exact (P.maps x z hz hx).1

def parameter (w : RealSpace (k+(P.n+P.n))) : RealSpace k := front (Nat.le_add_right ..) w

theorem continuous_parameter : Continuous P.parameter := continuous_pi fun _ => continuous_apply _

theorem parameter_append (x : RealSpace k) (z : Space P.n) :
    P.parameter (Fin.append x (Grid.split z)) = x := front_app _ _

theorem append_parameter (w : RealSpace (k+(P.n+P.n))) :
    Fin.append (P.parameter w) (Grid.split (Grid.join w)) = w := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]
    refine Fin.addCases (fun e => ?_) (fun e => ?_) a
    · rw [Grid.split,Fin.append_left]; rfl
    · rw [Grid.split,Fin.append_right]; rfl

theorem maps_parameter (w : RealSpace (k+(P.n+P.n))) (hw : w ∈ P.relation)
    (hz : Grid.join w ∈ regularDisc P.n P.s 1) :
    P.parameter w ∈ U ∧ φ (P.parameter w) = P.chart.map (Grid.join w) :=
  P.maps _ _ hz (by rwa [P.append_parameter])

variable {X : RealSpace k → Vector r} (Q : Pairing k r v b)

theorem graph_eq (hQ : Q.regular U) : valueGraph P.source (Q.value X) =
    P.rows.projection (Q.system P.recover P.n P.m) P.coefficients (X ∘ P.parameter) P.relation := by
  ext y
  let w := front (Nat.le_add_right (v+v) k) y
  let x := back (Nat.le_add_left k (v+v)) y
  have he : Fin.append w x = y := app_sides _
  rw [← he,mem_valueGraph]
  simp only [Presentation.projection,mem_ofPred_eq,Pairing.system_cartesian,Function.comp_apply,
    parameter_append]
  constructor
  · rintro ⟨⟨z,hz,hx⟩,h⟩
    refine ⟨z,hz,hx,?_⟩
    exact (Q.equations_iff _ _ _ _ _ _ _ (P.identity z hz) (hQ x (P.maps _ _ hz hx).1)).mpr h
  · rintro ⟨z,hz,hx,h⟩
    refine ⟨⟨z,hz,hx⟩,?_⟩
    exact (Q.equations_iff _ _ _ _ _ _ _ (P.identity z hz) (hQ x (P.maps _ _ hz hx).1)).mp h

def format (v : ℕ) := Presentation.format P.n P.m P.s P.l r P.d P.L k ((v+v)+k)

def degree (b : ℕ) := Presentation.degree P.n P.s P.l r P.L (b+1) k P.D

theorem graph_cost (Y : B.RealSolution U φ X) (hQ : Q.regular U) :
    Psi ((v+v)+k) (valueGraph P.source (Q.value X)) (P.format v) (P.degree b) := by
  rw [P.graph_eq Q hQ]
  exact Y.cost P.chart P.rows (Q.system P.recover P.n P.m) P.coefficients P.parameter P.relation
    P.left P.circle P.signs P.continuous_parameter.continuousOn P.maps_parameter

end Patch

end SharpPeriods.Horizontal