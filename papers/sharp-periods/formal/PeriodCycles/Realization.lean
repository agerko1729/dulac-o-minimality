module

public import PeriodCycles.Pairings
public import PeriodCycles.FaceMaps

@[expose] public section

/-!
# A semialgebraic realization and its transported integrals

One graph describes the realization on every face.
The form need only be regular and have semialgebraic
coefficients on the part of the fiber used by the chain.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory CategoryTheory Transport Transport.Flags Chains Volumes Boxes Charts

namespace Triangulation

variable {a n m N D : ℕ} {X : Type} [TopologicalSpace X]
  {B : Bundle (RealSpace a) X} {W : Set (RealSpace a)} (T : Triangulation B W)

/-- Embed or coordinatize the ambient family in a real
coordinate space. Only its restriction to the fibers
enters the integral. -/
structure Realization (m D : ℕ) where
  coordinates : C(X,RealSpace m)
  source : Set (RealSpace T.vertices)
  contains : unionFaces T.domain ⊆ source
  map : RealSpace (a+T.vertices) → RealSpace m
  graph : Signs (mapGraph (box W source) map) D
  agrees : ∀ t ht (x : unionFaces T.domain),
    map (Fin.append t x.val) = coordinates ((underlying (T.fiberIso t ht).hom x).val)

namespace Realization

variable {T} (R : T.Realization m D)

def toAmbient (t : RealSpace a) (ht : t ∈ W) : C(↥T.K,RealSpace m) :=
  R.coordinates.comp ((incl (B.locus t)).comp (underlying (T.inFiber t ht)))

theorem at_simplex (σ : pieces T.K n) (t : RealSpace a) (ht : t ∈ W) (x : simplex n) :
    R.toAmbient t ht (σ.val (enter x)) = R.map (Fin.append t (entry σ x.val)) := by
  have hx := entry_mem σ x.2
  rw [R.agrees t ht ⟨_,hx⟩]
  let y := σ.val (enter x)
  have he : underlying (coreMap T.domain T.boundary) y = ⟨_,hx⟩ := Subtype.ext (entry_eq σ x).symm
  exact congrArg (fun z => R.coordinates (underlying (T.fiberIso t ht).hom z).val) he

def data (ω : RealSpace (a+m) → Form n m ℂ) (t : RealSpace a) (σ : Simp T.K n) : ℂ := by
  classical
  exact if ht : t ∈ W then integrate ((R.toAmbient t ht).comp σ) (fun y => ω (Fin.append t y)) else 0

theorem data_eq (ω : RealSpace (a+m) → Form n m ℂ) (σ : pieces T.K n) (t : RealSpace a) (ht : t ∈ W) :
    R.data ω t σ.val = simplexIntegral (Jet.slice (sliceMap (entry σ) R.map) t)
      (fun y => ω (Fin.append t y)) := by
  simp only [data,dite_eq_left ht]
  apply integrate_eq
  intro x
  rw [slice_apply,ContinuousMap.comp_apply]
  exact R.at_simplex σ t ht x

def image (Y : Set T.K) (t : RealSpace a) (ht : t ∈ W) := R.toAmbient t ht '' Y

/-- On the boundary the form need only be defined on
the relative image, not on the ambient simplex. -/
structure Regular (Y : Set T.K) (ω : RealSpace (a+m) → Form n m ℂ) (H : ℕ) : Prop where
  continuous : ∀ t ht, ContinuousOn (fun y => ω (Fin.append t y)) (R.image Y t ht)
  coefficients : ∀ s, ∃ F, Signs (mapGraph F (Cycles.coefficients ω (coord s))) H ∧
    ∀ t ht y, y ∈ R.image Y t ht → Fin.append t y ∈ F

theorem coordinates_mem {Y : Set T.K} (σ : pieces T.K n) (hσ : σ.val ∈ within Y n)
    (t : RealSpace a) (ht : t ∈ W) :
    Jet.slice (sliceMap (entry σ) R.map) t '' simplex n ⊆ R.image Y t ht := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨σ.val (enter ⟨x,hx⟩),hσ _,?_⟩
  rw [slice_apply]
  exact R.at_simplex σ t ht ⟨x,hx⟩

def family {Y : Set T.K} {ω : RealSpace (a+m) → Form n m ℂ} (hω : R.Regular Y ω N)
    (σ : pieces T.K n) (hσ : σ.val ∈ within Y n) (hD : n+1+D ≤ N) : Family W n m N ℂ where
  map := sliceMap (entry σ) R.map
  form := ω
  graph := (graph_slice (entry_poly σ) (fun _ hx => R.contains (entry_mem σ hx)) R.graph).mono hD
  continuous t ht := by
    apply (sample_continuous ((R.toAmbient t ht).comp σ.val)).congr
    intro x hx
    rw [slice_apply,sample,asDelta_mem hx,ContinuousMap.comp_apply]
    exact (R.at_simplex σ t ht ⟨x,hx⟩).symm
  coefficients t ht := (hω.continuous t ht).mono (R.coordinates_mem σ hσ t ht)

def moment {Y : Set T.K} {ω : RealSpace (a+m) → Form n m ℂ} (hω : R.Regular Y ω N)
    (σ : pieces T.K n) (hσ : σ.val ∈ within Y n) (hD : n+1+D ≤ N) (hm : m ≤ N) : Moment W N where
  dim := n
  ambient := m
  dim_le := by omega
  ambient_le := hm
  chart := R.family hω σ hσ hD
  coefficients s := by
    obtain ⟨F,hF,he⟩ := hω.coefficients s
    exact ⟨F,hF,fun t x ht hx => he t ht _ (R.coordinates_mem σ hσ t ht ⟨x,hx,rfl⟩)⟩

theorem moment_eq {Y : Set T.K} {ω : RealSpace (a+m) → Form n m ℂ} (hω : R.Regular Y ω N)
    (σ : pieces T.K n) (hσ : σ.val ∈ within Y n) (hD : n+1+D ≤ N) (hm : m ≤ N)
    {t : RealSpace a} (ht : t ∈ W) :
    (R.moment hω σ hσ hD hm).value t = R.data ω t σ.val :=
  (R.data_eq ω σ t ht).symm

end Realization
end Triangulation

end SharpPeriods.Cycles
