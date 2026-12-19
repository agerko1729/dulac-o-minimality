module

public import SharpLN.CompactSources
public import SharpLN.CompactFrontier
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

/-!
# Dimension and projections of missing frontiers (§7.3)

Countably many differentiable charts of dimension at most `m`
suffice for the missing-frontier estimate. Smaller-dimensional
images give the nullity of the entire projected limit.
-/

namespace SharpLN.Presentation

open LN Filtration Set TopologicalSpace MeasureTheory Filter
open scoped Topology ENNReal NNReal

set_option autoImplicit false

noncomputable section

variable {n m k F D : ℕ}

theorem thin_null {S : Set (RealSpace n)} (h : dimH S < n) : volume S = 0 := by
  have he := hausdorffMeasure_of_dimH_lt (d := (n : ℝ≥0)) (by simpa using h)
  rw [← hausdorffMeasure_pi_real (ι := Fin n), Fintype.card_fin]
  exact he

/-- Countably many differentiable parametrizations. Domains need
not be open and the parametrizations need not be injective. -/
theorem chart_dimension {ι : Type*} [Countable ι] {S : Set (RealSpace n)}
    (a : ι → ℕ) (T : (i : ι) → Set (RealSpace (a i))) (f : (i : ι) → RealSpace (a i) → RealSpace n)
    (hd : ∀ i, a i ≤ m) (hf : ∀ i, DifferentiableOn ℝ (f i) (T i))
    (hs : S ⊆ ⋃ i, f i '' T i) : dimH S ≤ m := by
  refine (dimH_mono hs).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun i => ((hf i).dimH_image_le.trans (dimH_mono (subset_univ _))).trans ?_
  rw [Real.dimH_univ_pi_fin]
  exact_mod_cast hd i

def firstIndex (k m : ℕ) : Fin m ↪ Fin (k+m) :=
  ⟨Fin.castLE (Nat.le_add_left m k), Fin.castLE_injective _⟩

theorem firstCoords_eq (k m : ℕ) : firstCoords k m = project (firstIndex k m) := by
  induction m with
  | zero => exact funext fun _ => Subsingleton.elim _ _
  | succ m ih =>
    funext x
    refine funext (Fin.cases ?_ (fun i => ?_))
    · rfl
    · change firstCoords k m (Fin.tail x) i = _
      rw [ih]
      rfl

private theorem coord_selected (j : Fin k) (m : ℕ) (i : Fin (1+m)) :
    ∃ a : Fin (k+m), ∀ x, withCoord j m x i = x a := by
  induction m with
  | zero => exact ⟨j, fun _ => rfl⟩
  | succ m ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨0, fun _ => rfl⟩
    · obtain ⟨a, ha⟩ := ih i
      exact ⟨a.succ, fun x => ha (Fin.tail x)⟩

private theorem differentiable_withCoord (j : Fin k) (m : ℕ) : Differentiable ℝ (withCoord j m) := by
  apply differentiable_pi.mpr
  intro i
  obtain ⟨a, ha⟩ := coord_selected j m i
  simp only [ha]
  fun_prop

theorem augmented_null {S : Set (RealSpace (k+m))} (h : dimH S ≤ m) (j : Fin k) :
    volume (withCoord j m '' S) = 0 := by
  apply thin_null
  exact (((differentiable_withCoord j m).differentiableOn.dimH_image_le).trans h).trans_lt
    (by exact_mod_cast (show m < 1+m by omega))

variable {R : Blocks} {E : ℕ → ℕ}

/-- A compact missing part of a limit of increasing presentations of
Hausdorff dimension at most the target arity projects to a null set. -/
theorem SourceEstimate.missing_projection (h : SourceEstimate R E)
    {p : ℕ → Compact (k+m)} {L : Compact (k+m)}
    (ht : Tendsto p atTop (𝓝 L)) (hm : Monotone p)
    {v w : RealSpace (k+m)} (hb : ∀ i, (p i : Set (RealSpace (k+m))) ⊆ Icc v w)
    (hp : ∀ i, p i ∈ family (sources R) (k+m) F D)
    (hz : ∀ i, dimH (p i : Set (RealSpace (k+m))) ≤ m)
    {S : Set (RealSpace (k+m))} (hs : IsCompact S) (hs' : S ⊆ L)
    (hd : ∀ i, Disjoint S (p i : Set (RealSpace (k+m)))) :
    volume (project (firstIndex k m) '' S) = 0 := by
  rw [← firstCoords_eq]
  let d := D + (2*(k+m)+2)
  refine Presentation.missing_projection (M := cutDegree D d ((d+2)^E F)) ht hm hb ?_
    (fun i j => augmented_null (hz i) j) hs hs' hd
  intro i a b
  obtain ⟨K, hK, he⟩ := family_box (hp i) le_rfl
    (fun a b => h.cutBounds isClosed_Icc (signs_box a b)) a b
  rw [← he]
  exact family_components hK

/-- If each projection has dimension strictly below its arity, the
entire limiting projection is null. -/
theorem SourceEstimate.thin_projection (h : SourceEstimate R E)
    {p : ℕ → Compact n} {L : Compact n} (e : Fin m ↪ Fin n)
    (ht : Tendsto p atTop (𝓝 L))
    {v w : RealSpace n} (hb : ∀ i, (p i : Set (RealSpace n)) ⊆ Icc v w)
    (hp : ∀ i, p i ∈ family (sources R) n F D)
    (hz : ∀ i, dimH (project e '' (p i : Set (RealSpace n))) < m) :
    volume (project e '' (L : Set (RealSpace n))) = 0 := by
  refine h.null_limit ((continuous_projectSet e).tendsto L |>.comp ht)
    (v := project e v) (w := project e w) ?_ (fun i => family_projection (hp i) e)
    (fun i => thin_null (hz i))
  rintro i _ ⟨x, hx, rfl⟩
  exact ⟨fun j => (hb i hx).1 (e j), fun j => (hb i hx).2 (e j)⟩

end

end SharpLN.Presentation
