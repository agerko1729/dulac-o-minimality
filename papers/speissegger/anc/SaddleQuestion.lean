module
public import Speissegger.FamilyQuestion

@[expose] public section
noncomputable section
open Set Metric Speissegger.Question Speissegger.FamilyQuestion
namespace Speissegger.Saddle
set_option autoImplicit false

abbrev Param (m : ℕ) := Fin m → ℝ

/-- Two distinct real eigenvalues of the phase derivative at the reference point. -/
def Simple (L : Plane →L[ℝ] Plane) :=
  ∃ (p q : ℝ) (v w : Plane), q < p ∧ v ≠ 0 ∧ w ≠ 0 ∧
    L v = p • v ∧ L w = q • w

def box {m : ℕ} (a : Param m) (o : Plane) (e : Plane ≃L[ℝ] Plane) (r : ℝ) :
    Set (Param m × Plane) :=
  {w | (w.1,e.symm w.2) ∈ ball (a,e.symm o) r}

def passages {A : Type} (V : A × Plane → Plane) (D H : Set (A × Plane)) :
    Set (A × Plane × Plane) :=
  {w | ∃ T η, Segment (fun z => V (w.1,z)) (fibre H w.1) (fibre D w.1) η T ∧
    η 0 = w.2.1 ∧ η T = w.2.2}

/-- Corollary 6.3. All endpoints are in the original coordinates.
D contains the entire closed segment. H restricts the open segment only. -/
def Families (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ (m : ℕ) (V : Param m × Plane → Plane) a o,
    AnalyticAt ℝ V (a,o) → Simple (fderiv ℝ (fun z => V (a,z)) o) →
    ∃ e : Plane ≃L[ℝ] Plane,
    ∃ R > (0:ℝ), ∀ r ∈ Ioc 0 R, let D := box a o e r
      Names L D ∧ Names L (passages V D univ) ∧
      ∀ Y, Given L Y → Names L (passages V D Y) ∧
        Names L {w ∈ passages V D Yᶜ | (w.1,w.2.2) ∈ Y}

end Speissegger.Saddle
