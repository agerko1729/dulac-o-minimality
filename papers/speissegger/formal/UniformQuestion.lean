module

public import OutgoingQuestion

/-! # A single finite family of cells for all parameter values -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.Strata.Family
open Question
open FamilyQuestion (fibre Given restrictedField)

variable {A : Type}

/-- The index set stays fixed. Only empty entries are discarded at specialization. -/
def cells {X ι : Type} (W : ι → Set (A × X)) (a : A) : Set (Set X) :=
  {H | H.Nonempty ∧ ∃ i, fibre (W i) a = H}

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Cell membership and transversality are definable with the parameters
free. Each specialized cell is also definable over just its own field. -/
def Uniform (L : FirstOrder.Language.{0,0}) [L.Structure ℝ]
    (V : A × Plane → Plane) {m : ℕ} (W : Fin m → Set (A × Plane))
    (g : A → Set Plane → Bool) : Prop :=
  (∀ i, Orders.Defined L (W i) ∧ Orders.Defined L {a | g a (fibre (W i) a) = true}) ∧
    ∀ a, Planar (fun z => V (a,z)) (cells W a) (g a)

def PlanarClaims : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (V : A × Plane → Plane), Given restrictedField (graph univ V) →
    ∃ (m : ℕ) (W : Fin m → Set (A × Plane)) (g : A → Set Plane → Bool),
      Uniform restrictedField V W g

/-- The frontier condition holds on the entire sphere, including the omitted
point. For analytic members we also identify the maximal-leaf progression. -/
def Spherical (X : Space → Space) (K : Set (Set Plane)) (g : Set Plane → Bool) : Prop :=
  let J := insert {omitted} (interiors K)
  let G := selected (planeField X) K g false
  let T := ⋃₀ selected (planeField X) K g true
  let W := gates T (decide (X omitted ≠ 0))
  let C := interiors G
  Partition J sphere ∧ Incident J ∧
    (AnalyticField X →
      Adapted X T G ∧ W ∪ ⋃₀ C = {z ∈ sphere | X z ≠ 0} ∧
        Outgoing X K g ∧ LeafGate.Coverage X W C ∧
        (∀ x y, LeafGate.nextEnd X W C x y ↔ Plain.Next X W C x y) ∧
        LeafGate.endGraph X W C = forwardGraph X W C)

def SphereClaims : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (X : A × Space → Space), Given restrictedField (graph (univ ×ˢ sphere) X) →
    ∃ (m : ℕ) (W : Fin m → Set (A × Plane)) (g : A → Set Plane → Bool),
      Uniform restrictedField (fun p => planeField (fun z => X (p.1,z)) p.2) W g ∧
      ∀ a, Spherical (fun z => X (a,z)) (cells W a) (g a)

end Speissegger.Strata.Family
