module

public import GlobalQuestion

@[expose] public section
noncomputable section
open Set 
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open CycleQuestion (Orbit LimitCycle sectionImage IsolatedFixed)
open LocalCycles (OpenOn)
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A transverse open C¹ graph, possibly empty. -/
def Transversal (X : Plane → Plane) (S : Set Plane) :=
  ∃ (I : Set ℝ) (f : ℝ → ℝ), IsOpen I ∧ I.OrdConnected ∧
    (∀ t ∈ I, DifferentiableAt ℝ f t) ∧ ContinuousOn (deriv f) I ∧
    S = (fun t => (t,f t)) '' I ∧
    ∀ t ∈ I, (X (t,f t)).1 * deriv f t - (X (t,f t)).2 ≠ 0

/-- The zero extension makes a regular segment stay in the phase domain.
The orbits being detected are nonconstant periodic solutions in that
domain, with isolation among entire such orbits. -/
def Report (L : FirstOrder.Language) [L.Structure ℝ]
    (V : A × E → E) (D : Set (A × E)) (M : Set E) (φ : Plane → E)
    (X : A → Plane → Plane) (W : Set (A × Plane)) :=
  Names L W ∧
  (∀ a, Transversal (X a) (fibre W a) ∧ sectionImage φ W a ⊆ M ∩ fibre D a) ∧
  (∀ a C, Orbit (M ∩ fibre D a) (fun z => V (a,z)) C →
    (C ∩ sectionImage φ W a).Subsingleton) ∧
  ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (R : Set ((B × A) × E)), Given L R →
    let G := LocalCycles.graph (D.indicator V) M M φ W R
    Names L G ∧
    (∀ b a u v w, ((b,a),u,v) ∈ G → ((b,a),u,w) ∈ G → v = w) ∧
    (∀ b a u, ((b,a),u,u) ∈ G ↔ ∃ x, (a,x) ∈ W ∧ x.1 = u ∧
      ∃ C, Orbit (M ∩ fibre D a) (fun z => V (a,z)) C ∧ C ⊆ fibre R (b,a) ∧ φ x ∈ C) ∧
    ∀ b a, OpenOn (M ∩ fibre D a) (fibre R (b,a)) → ∀ u, IsolatedFixed G (b,a) u ↔
      ∃ x, (a,x) ∈ W ∧ x.1 = u ∧
        ∃ C, LimitCycle (M ∩ fibre D a) (fun z => V (a,z)) C ∧ C ⊆ fibre R (b,a) ∧ φ x ∈ C

def SmoothPlane (L : FirstOrder.Language) [L.Structure ℝ] (V : A × Plane → Plane) (D : Set (A × Plane)) :=
  ∃ (m : ℕ) (W : Fin m → Set (A × Plane)),
    (∀ i, Report L V D univ id (fun a z => V (a,z)) (W i)) ∧
    ∀ a C, Orbit (univ ∩ fibre D a) (fun z => V (a,z)) C → ∃ i, (C ∩ fibre (W i) a).Nonempty

def SmoothSphere (L : FirstOrder.Language) [L.Structure ℝ] (V : A × Space → Space) (D : Set (A × Space)) :=
  ∃ (m : ℕ) (n : Fin m → Space) (W : Fin m → Set (A × Plane)),
    (∀ i, n i ∈ sphere ∧ Report L V D sphere (fromChart (n i))
      (fun a => chartVelocity (n i) (fun z => V (a,z))) (W i)) ∧
    ∀ a C, Orbit (sphere ∩ fibre D a) (fun z => V (a,z)) C →
      ∃ i, (C ∩ sectionImage (fromChart (n i)) (W i) a).Nonempty

def Families (L : FirstOrder.Language) [L.Structure ℝ] :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A],
    (∀ (V : A × Plane → Plane) D, Given FamilyQuestion.restrictedField (Question.graph D V) →
      FamilyQuestion.Planar D V → SmoothPlane L V D) ∧
    (∀ (V : A × Space → Space) D, Given FamilyQuestion.restrictedField (Question.graph D V) →
      FamilyQuestion.Spherical D V → SmoothSphere L V D)

end Speissegger.GlobalSections
