module
public import Speissegger.SurfaceQuestion

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Extra
open Question FamilyQuestion
set_option autoImplicit false

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The field ignores the second parameter. The target can use both. -/
def cuts {C : Type} (V : A × E → E) (D : Set (A × E)) (M : Set E) (d : E → E → ℝ)
    (γ : ℝ → E) (B : Set A) (δ : ℝ) (Y : Set ((A × C) × E)) : Set (((A × C) × E × E) × ℝ) :=
  SurfaceQuestion.passages (fun w : (A × C) × E => V (w.1.1,w.2)) {w | (w.1.1,w.2) ∈ D}
    M d γ (Prod.fst ⁻¹' B) δ Y

/-- The coefficient neighbourhood and tolerance are chosen before the target,
    with no boundedness or regularity assumption on the extra parameters. -/
def Local (L : FirstOrder.Language) [L.Structure ℝ] (V : A × E → E)
    (D : Set (A × E)) (M : Set E) (d : E → E → ℝ) :=
  ∀ (P : Set A) (a : A) (γ : ℝ → E), Given L P → a ∈ P →
    Given L (graph (Icc 0 1) γ) → ContinuousOn γ (Icc 0 1) → MapsTo γ (Icc 0 1) M →
    SurfaceQuestion.endpoint V D M P (a,γ 0) → SurfaceQuestion.endpoint V D M P (a,γ 1) →
    ∀ (C : Type) [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C],
      ∃ B ∈ 𝓝[P] a, B ⊆ P ∧ Names L B ∧ ∃ δ > (0:ℝ), ∀ Y : Set ((A × C) × E), Given L Y →
        Names L (cuts V D M d γ B δ Y) ∧
        Names L {w ∈ cuts V D M d γ B δ Y | (w.1.1,w.1.2.2) ∈ Y}

def Families (L : FirstOrder.Language) [L.Structure ℝ] :=
  (∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A],
    (∀ (V : A × Plane → Plane) D, Given restrictedField (graph D V) → Planar D V →
      Local L V D univ distance) ∧
    (∀ (V : A × Space → Space) D, Given restrictedField (graph D V) → Spherical D V →
      Local L V D sphere CycleQuestion.chord)) ∧
  ∀ k, Local L (CycleQuestion.plane k) univ univ distance ∧
    Local L (CycleQuestion.compactified k) univ sphere CycleQuestion.chord

end Speissegger.Extra
