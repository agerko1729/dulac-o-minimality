module
public import OrdersQuestion
public import Speissegger.QuestionCells
public import LeafGateQuestion

/-! # A cylindrical sign stratification with regular gates on the sphere -/

@[expose] public section
noncomputable section
open Set Topology
namespace Speissegger.Strata
open Question
set_option autoImplicit false

/-- Real parameters, the ordered field operations, and linear substitutions
in the single planar velocity graph. -/
def velocityPred (V : Plane → Plane) : Predicates :=
  fun k => {S | ∃ e : (Fin k → ℝ) →L[ℝ] Plane × Plane, S = e ⁻¹' graph univ V}

abbrev over (V : Plane → Plane) := Orders.fieldLanguage (velocityPred V)

def COne (f : ℝ → ℝ) (I : Set ℝ) :=
  (∀ x ∈ I, DifferentiableAt ℝ f x) ∧ ContinuousOn (deriv f) I

def sign (H : Set Plane) (f : Plane → ℝ) :=
  (∀ z ∈ H, f z < 0) ∨ (∀ z ∈ H, f z = 0) ∨ (∀ z ∈ H, 0 < f z)

def determinant (V : Plane → Plane) (f : ℝ → ℝ) (x : ℝ) :=
  (V (x,f x)).1 * deriv f x - (V (x,f x)).2

/-- The flag is used on the regular locus only. True marks a point
or a transverse arc. False marks a tangent arc or an open band. -/
inductive Shape (V : Plane → Plane) : Set Plane → Bool → Prop
  | point (z : Plane) : Shape V {z} true
  | vertical (p : ℝ) {I : Set ℝ} {b : Bool} (hi : openInterval I)
      (hv : ∀ y ∈ I, (V (p,y)).1 ≠ 0 ↔ b = true) : Shape V ({p} ×ˢ I) b
  | arc {I : Set ℝ} {f : ℝ → ℝ} {b : Bool} (hi : openInterval I) (hf : COne f I)
      (hv : ∀ x ∈ I, determinant V f x ≠ 0 ↔ b = true) : Shape V (graph I f) b
  | band {I : Set ℝ} {l u : Option (ℝ → ℝ)} (hi : openInterval I)
      (hl : ∀ f, l = some f → COne f I) (hu : ∀ f, u = some f → COne f I)
      (hne : ∀ x ∈ I, (intervalAt l u x).Nonempty) (ho : IsOpen (strip I l u)) :
      Shape V (strip I l u) false

def Incident {E : Type} [TopologicalSpace E] (K : Set (Set E)) :=
  ∀ H ∈ K, ∀ D ∈ K, (D ∩ closure H).Nonempty → D ⊆ closure H

def Partition {E : Type} (K : Set (Set E)) (M : Set E) :=
  K.Finite ∧ ⋃₀ K = M ∧ (∀ H ∈ K, H.Nonempty) ∧
    ∀ H ∈ K, ∀ D ∈ K, H ≠ D → Disjoint H D

def Planar (V : Plane → Plane) (K : Set (Set Plane)) (g : Set Plane → Bool) :=
  Partition K univ ∧ Incident K ∧
  (∀ H ∈ K, ∀ D ∈ K, ((Prod.fst '' H) ∩ (Prod.fst '' D)).Nonempty →
    Prod.fst '' H = Prod.fst '' D) ∧
  ∀ H ∈ K, Orders.Defined (over V) H ∧ Shape V H (g H) ∧
    sign H (fun z => (V z).1) ∧ sign H (fun z => (V z).2)

def selected (V : Plane → Plane) (K : Set (Set Plane)) (g : Set Plane → Bool) (b : Bool) :=
  {H ∈ K | (∀ z ∈ H, V z ≠ 0) ∧ g H = b}

def Claims : Prop :=
  ∀ X, AnalyticField X → ∃ K g, let V := planeField X
    let J := insert {omitted} (interiors K)
    let G := selected V K g false
    let T := ⋃₀ selected V K g true
    let W := gates T (decide (X omitted ≠ 0))
    let C := interiors G
    Planar V K g ∧ Partition J sphere ∧ Incident J ∧
    Adapted X T G ∧ W ∪ ⋃₀ C = {z ∈ sphere | X z ≠ 0} ∧
    LeafGate.Coverage X W C ∧
    (∀ x y, LeafGate.nextEnd X W C x y ↔ Plain.Next X W C x y) ∧
    LeafGate.endGraph X W C = forwardGraph X W C

end Speissegger.Strata
