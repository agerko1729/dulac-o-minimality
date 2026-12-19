module

public import SharpLN.Sheets
public import SharpLN.PolyCurveFibers
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.Compactness.Lindelof

/-!
# Inverse charts for the top piece in Lemma 2.1

Retain each point in the first chart that contains it. The resulting
disjoint pieces have measurable parameter domains and target images.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Sheets

open FiberDescent Set Function MeasureTheory
open scoped Topology ENNReal

variable {X : Type*} [TopologicalSpace X] {k : ℕ}

/-- Parametrize a neighborhood on which the map is injective. -/
structure Chart (g : X → E k) where
  V : Set (E k)
  param : E k → X
  openV : IsOpen V
  open_image : IsOpen (param '' V)
  cont : ContinuousOn param V
  inject : InjOn (g ∘ param) V
  diff : ∀ t ∈ V, DifferentiableAt ℝ (g ∘ param) t

variable {g : X → E k}

structure Atlas (g : X → E k) where
  chart : ℕ → Chart g
  cover : ∀ x, ∃ i, x ∈ (chart i).param '' (chart i).V

theorem atlas_of_charts [SecondCountableTopology X] [Nonempty X]
    (h : ∀ x : X, ∃ c : Chart g, x ∈ c.param '' c.V) : Nonempty (Atlas g) := by
  choose c hc using h
  obtain ⟨l, hl⟩ := isLindelof_univ.indexed_countable_subcover
    (fun x => (c x).param '' (c x).V) (fun x => (c x).open_image)
    (fun x _ => mem_iUnion_of_mem x (hc x))
  exact ⟨⟨fun i => c (l i), fun x => mem_iUnion.mp (hl (mem_univ x))⟩⟩

namespace Atlas

noncomputable section

variable (a : Atlas g)

def split : Split g := by
  classical
  refine ⟨fun x => Nat.find (a.cover x), ?_⟩
  intro x y hxy hN
  change Nat.find (a.cover x) = Nat.find (a.cover y) at hN
  have hx := Nat.find_spec (a.cover x)
  have hy := Nat.find_spec (a.cover y)
  rw [← hN] at hy
  obtain ⟨u, hu, he⟩ := hx
  obtain ⟨v, hv, he'⟩ := hy
  let N := Nat.find (a.cover x)
  have h : u = v := (a.chart N).inject hu hv
    ((congrArg g he).trans (hxy.trans (congrArg g he').symm))
  exact he.symm.trans ((congrArg (a.chart N).param h).trans he')

def before (i : ℕ) : Set X :=
  ⋃ j, ⋃ (_ : j < i), (a.chart j).param '' (a.chart j).V

theorem label_iff (x : X) (i : ℕ) :
    a.split.label x = i ↔ x ∈ (a.chart i).param '' (a.chart i).V ∧ x ∉ a.before i := by
  classical
  change Nat.find (a.cover x) = i ↔ _
  simp only [before, mem_iUnion, not_exists]
  constructor
  · rintro rfl
    exact ⟨Nat.find_spec (a.cover x), fun j hj => Nat.find_min (a.cover x) hj⟩
  · rintro ⟨hx, h⟩
    exact le_antisymm (Nat.find_min' (a.cover x) hx)
      (le_of_not_gt (fun hj => h _ hj (Nat.find_spec (a.cover x))))

def domain (i : ℕ) : Set (E k) :=
  (a.chart i).V \ ((a.chart i).V ∩ (a.chart i).param ⁻¹' a.before i)

def map (i : ℕ) : E k → E k := g ∘ (a.chart i).param

theorem image_domain (i : ℕ) : a.map i '' a.domain i = a.split.target i := by
  ext y
  constructor
  · rintro ⟨t, ⟨hv, hn⟩, rfl⟩
    refine ⟨(a.chart i).param t, (a.label_iff _ _).mpr ⟨⟨t, hv, rfl⟩, ?_⟩, rfl⟩
    exact fun h => hn ⟨hv,h⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨⟨t, ht, rfl⟩, hn⟩ := (a.label_iff _ _).mp hx
    exact ⟨t, ⟨ht, fun h => hn h.2⟩, rfl⟩

theorem measurable_domain (i : ℕ) : MeasurableSet (a.domain i) := by
  have ho : IsOpen (a.before i) := isOpen_iUnion fun j => isOpen_iUnion fun _ =>
    (a.chart j).open_image
  exact (a.chart i).openV.measurableSet.diff
    ((a.chart i).cont.isOpen_inter_preimage (a.chart i).openV ho).measurableSet

theorem derivative (i : ℕ) :
    ∀ t ∈ a.domain i, HasFDerivWithinAt (a.map i) (fderiv ℝ (a.map i) t) (a.domain i) t :=
  fun t ht => ((a.chart i).diff t ht.1).hasFDerivAt.hasFDerivWithinAt

theorem inj (i : ℕ) : InjOn (a.map i) (a.domain i) :=
  (a.chart i).inject.mono sdiff_subset

theorem measurable_target (i : ℕ) : MeasurableSet (a.split.target i) := by
  rw [← a.image_domain i]
  exact measurable_image_of_fderivWithin (a.measurable_domain i) (a.derivative i) (a.inj i)

/-- Area formula with multiplicity, even for infinite fibers or total area. -/
theorem jacobian (w : E k → ℝ≥0∞) (hw : Measurable w) :
    ∫⁻ y, mass g y * w y = ∑' i, ∫⁻ t in a.domain i,
      ENNReal.ofReal |(fderiv ℝ (a.map i) t).det| * w (a.map i t) := by
  rw [a.split.area a.measurable_target w hw]
  apply tsum_congr
  intro i
  rw [← a.image_domain i]
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (a.measurable_domain i)
    (a.derivative i) (a.inj i) w

end
end Atlas
end SharpLN.Sheets
