module

public import SharpLN.MinorCharts
public import SharpLN.PolyIncidence
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The count on sheets of coordinate projections

Every retained point is isolated in the corresponding affine
section of the whole piece. The section can also have non-isolated
points. The semialgebraic bound counts only the isolated points.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Sheets

open Set Function FiberDescent Minors MvPolynomial MeasureTheory
open scoped Topology ENNReal

noncomputable section

variable {m k D : ℕ}

def equations (s : Fin k → Fin m) (y : E k) : Finset (MvPolynomial (Fin m) ℝ) :=
  Finset.univ.image fun i => X (s i) - C (y i)

theorem incidence_iff (S : Set (E m)) (s : Fin k → Fin m) (y : E k) (x : E m) :
    x ∈ incidence S (equations s y) ↔ x ∈ S ∧ projection s x = y := by
  simp only [incidence, mem_ofPred_eq, equations, Finset.forall_mem_image, Finset.mem_univ,
    forall_const, eval_sub, eval_X, eval_C, sub_eq_zero, coords]
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨hx, by ext i; exact @he i⟩
  · rintro ⟨hx, he⟩
    exact ⟨hx, fun i => congrArg (fun u : E k => u i) he⟩

theorem projected_bound {S : Set (E m)} (h : SignBudget coords S D)
    (s : Fin k → Fin m) (y : E k) :
    (isolated (incidence S (equations s y))).encard ≤ ((D+k+4)^componentExponent m : ℕ) := by
  apply h.incidence_bound
  · exact Finset.card_image_le.trans (by simp)
  · rintro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact (totalDegree_sub _ _).trans (by simp)

variable {p : Piece m k} {C : ℝ} {a : Atlas p.map}

/-- The projection can vary between charts. -/
structure Selection (a : Atlas p.map) (C : ℝ) where
  choose : ∀ i, Control p C (a.chart i)

namespace Selection

variable (h : Selection a C)

def sectionMap (i : ℕ) : E k → E k := proj p (h.choose i).index ∘ (a.chart i).param

def picked (x : p.source) := proj p (h.choose (a.split.label x)).index x

theorem inject (i : ℕ) :
    InjOn (proj p (h.choose i).index) ((a.chart i).param '' (a.chart i).V) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ he
  exact congrArg _ ((h.choose i).inject hu hv he)

def split : Split h.picked where
  label := a.split.label
  unique x y he hn := by
    unfold picked at he
    rw [hn] at he
    exact h.inject _ ((a.label_iff _ _).mp hn).1 ((a.label_iff _ _).mp rfl).1 he

theorem image_domain (i : ℕ) : h.sectionMap i '' a.domain i = h.split.target i := by
  ext y
  constructor
  · rintro ⟨t, ⟨hv, hn⟩, rfl⟩
    have hi := (a.label_iff _ _).mpr ⟨⟨t, hv, rfl⟩, fun hh => hn ⟨hv, hh⟩⟩
    exact ⟨_, hi, by unfold picked; rw [hi]; rfl⟩
  · rintro ⟨x, hx, rfl⟩
    change a.split.label x = i at hx
    unfold picked
    rw [hx]
    obtain ⟨⟨t, ht, rfl⟩, hn⟩ := (a.label_iff _ _).mp hx
    exact ⟨t, ⟨ht, fun h => hn h.2⟩, rfl⟩

theorem isolated_mem (x : p.source) (y : E k) (hy : h.picked x = y) :
    x.val ∈ isolated (incidence p.source (equations (h.choose (a.split.label x)).index y)) := by
  let i := a.split.label x
  have hm : x ∈ (a.chart i).param '' (a.chart i).V := ((a.label_iff x i).mp rfl).1
  obtain ⟨U, ho, he⟩ := isOpen_induced_iff.mp (a.chart i).open_image
  have hx : x ∈ Subtype.val ⁻¹' U := he.symm ▸ hm
  refine ⟨(incidence_iff _ _ _ _).mpr ⟨x.prop, hy⟩, ?_⟩
  filter_upwards [ho.mem_nhds hx] with z hz hez
  obtain ⟨hzS, hv⟩ := (incidence_iff _ _ _ _).mp hez
  have hn : (⟨z, hzS⟩ : p.source) ∈ Subtype.val ⁻¹' U := hz
  have ht : (⟨z, hzS⟩ : p.source) = x := h.inject i (he ▸ hn) hm (hv.trans hy.symm)
  exact congrArg Subtype.val ht

theorem count (hp : SignBudget coords p.source D) (y : E k) :
    mass h.picked y ≤ (↑(m^k * (D+k+4)^componentExponent m) : ℝ≥0∞) := by
  classical
  let Z (s : Fin k → Fin m) := isolated (incidence p.source (equations s y))
  have he : Subtype.val '' (h.picked ⁻¹' {y}) ⊆ ⋃ s, Z s := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion_of_mem _ (h.isolated_mem x y hx)
  apply ENat.toENNReal_le_natCast.mpr
  calc
    _ = (Subtype.val '' (h.picked ⁻¹' {y})).encard := (Subtype.val_injective.encard_image _).symm
    _ ≤ (⋃ s, Z s).encard := encard_mono he
    _ ≤ ∑ s, (Z s).encard := encard_iUnion_le_of_fintype _
    _ ≤ ∑ _s : Fin k → Fin m, (((D+k+4)^componentExponent m : ℕ) : ℕ∞) :=
      Finset.sum_le_sum fun s _ => projected_bound hp s y
    _ = _ := by simp

end Selection
end
end SharpLN.Sheets
