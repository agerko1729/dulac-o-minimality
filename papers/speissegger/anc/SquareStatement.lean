module
public import Speissegger.CycleQuestion

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Square
open Question CycleQuestion
set_option autoImplicit false

def f (x : ℝ) := x * (1-x)
def H (z : Plane) := f z.1 * f z.2
def gradient (z : Plane) : Plane := ((1-2*z.1)*f z.2, f z.1*(1-2*z.2))
def velocity (z : Plane) : Plane := ((gradient z).2, -(gradient z).1)
def unfoldField (h : ℝ) (z : Plane) := velocity z + (h*(h-H z)) • gradient z
def shifted (a : ℝ) (z : Plane) := velocity (z.1-a,z.2)
def box : Set Plane := Ioo 0 1 ×ˢ Ioo 0 1
def level (h : ℝ) : Set Plane := {z ∈ box | H z = h}
def rim : Set Plane := (Icc 0 1 ×ˢ Icc 0 1) \ box
def edge (i : Fin 4) (s : ℝ) : Plane :=
  ![(s,0), (1,s), (1-s,1), (0,1-s)] i

/-- Four heteroclinic orbits, in positive physical time, meeting cyclically. -/
def Polycycle : Prop :=
  rim = (⋃ i, edge i '' Icc 0 1) ∧ ∀ i,
    velocity (edge i 0) = 0 ∧ edge i 1 = edge (i+1) 0 ∧
    ∃ η : ℝ → Plane, Function.Injective η ∧ range η = edge i '' Ioo 0 1 ∧
      (∀ t, HasDerivAt η (velocity (η t)) t ∧ velocity (η t) ≠ 0) ∧
      Tendsto η atBot (𝓝 (edge i 0)) ∧ Tendsto η atTop (𝓝 (edge i 1))

/-- A uniform two-sided Hausdorff estimate in the product metric. -/
def Approaches : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ h ∈ Ioo 0 δ,
    (∀ z ∈ level h, ∃ w ∈ rim, dist z w < ε) ∧
    (∀ w ∈ rim, ∃ z ∈ level h, dist w z < ε)

/-- A regular first hit of the entire line x = b, inside the local square. -/
def ReferenceHit (b u : ℝ) : Prop :=
  (velocity (u,b)).2 < 0 ∧ 0 < (velocity (b,u)).1 ∧
  ∃ T η, FamilyQuestion.Segment velocity {z | z.1 < b}
      (Icc u b ×ˢ Icc u b) η T ∧ η 0 = (u,b) ∧ η T = (b,u)

/-- Even allowing extra excursions cannot provide a hit. -/
def NoHit (X : Plane → Plane) (b u : ℝ) : Prop :=
  ∀ (T : ℝ) (η : ℝ → Plane), 0 < T →
    (∀ t ∈ Icc 0 T, HasDerivAt η (X (η t)) t) → η 0 = (u,b) → (η T).1 ≠ b

def Claim : Prop :=
  Polycycle ∧ Approaches ∧
  (∀ h ∈ Ioo (0:ℝ) (1/16), LimitCycle univ (unfoldField h) (level h)) ∧
  (∀ b ∈ Ioo (0:ℝ) (1/2), ∀ u ∈ Ioo 0 b, ReferenceHit b u ∧
    ∀ a ∈ Ioo u b, NoHit (shifted a) b u) ∧
  ∃ p q : ℝ → Data 7, Continuous p ∧ Continuous q ∧ p 0 = q 0 ∧
    (∀ h z, plane 7 (p h,z) = unfoldField h z) ∧
    (∀ a z, plane 7 (q a,z) = shifted a z) ∧
    (∀ b ∈ Ioo (0:ℝ) (1/2), ∀ U ∈ 𝓝 (p 0), ∀ δ > (0:ℝ),
      ∃ c ∈ U, ∃ u ∈ Ioo 0 (min b δ), NoHit (fun z => plane 7 (c,z)) b u)
end Speissegger.Square
