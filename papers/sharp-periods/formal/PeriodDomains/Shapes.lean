module

public import PeriodDomains.Roots
public import PeriodDomains.Signs
public import SharpLN.VerticalCells

@[expose] public section

/-!
# Polynomial sign cylinders are recursive cells

Each root wall is itself a sign region. The two finite sides
of a sector, when present, come from the nearest roots of
one sample fiber. Their order is preserved on the whole base.
-/

set_option autoImplicit false

noncomputable section

open Set SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Delineation
open SharpLN.SmoothSA (Pol)

namespace SharpPeriods.Boxes

variable {n D : ℕ} {B : Set (RealSpace n)}

private theorem lower (R : Finset ℝ) (f : ℝ → RealSpace n → ℝ)
    (hf : ∀ r ∈ R, SectionOn B (f r)) (ho : ∀ y ∈ B, MonotoneOn (fun r => f r y) R) :
    ∃ lo : Wall n, (∀ g ∈ lo, SectionOn B g) ∧ ∀ y ∈ B, ∀ t : ℝ,
      (∀ g ∈ lo, g y < t) ↔ ∀ r ∈ R, f r y < t := by
  by_cases he : R.Nonempty
  · let a := R.max' he
    have ha := R.max'_mem he
    refine ⟨some (f a), by simpa using hf a ha, fun y hy t => ?_⟩
    simp only [Option.mem_def, Option.some.injEq, forall_eq']
    exact ⟨fun ht r hr => (ho y hy hr ha (R.le_max' r hr)).trans_lt ht, fun ht => ht a ha⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact ⟨none, by simp⟩

private theorem upper (R : Finset ℝ) (f : ℝ → RealSpace n → ℝ)
    (hf : ∀ r ∈ R, SectionOn B (f r)) (ho : ∀ y ∈ B, MonotoneOn (fun r => f r y) R) :
    ∃ hi : Wall n, (∀ g ∈ hi, SectionOn B g) ∧ ∀ y ∈ B, ∀ t : ℝ,
      (∀ g ∈ hi, t < g y) ↔ ∀ r ∈ R, t < f r y := by
  by_cases he : R.Nonempty
  · let a := R.min' he
    have ha := R.min'_mem he
    refine ⟨some (f a), by simpa using hf a ha, fun y hy t => ?_⟩
    simp only [Option.mem_def, Option.some.injEq, forall_eq']
    exact ⟨fun ht r hr => ht.trans_le (ho y hy ha hr (R.min'_le r hr)), fun ht => ht a ha⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact ⟨none, by simp⟩

private theorem tower_above {s : Finset (Pol (n+1))} {t : Finset (Pol n)}
    (hs : ListBound s D) (ht : Delineation.project (lifting s D) (D+1) ⊆ t)
    (hc : Cylindrical t) (z : RealSpace (n+1)) :
    Above (region t (Fin.init z)) (region (tower s D t) z) := by
  classical
  let x := Fin.init z
  let u := z (Fin.last n)
  let B := region t x
  let a : B := ⟨x, reg_refl t x⟩
  let P := lifting s D
  let H := on_region hs ht x
  let h := lifting_full hs.degree
  let R := realRoots P x
  have : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp (hc.connected x)
  let f (r : ℝ) (y : RealSpace n) := if hy : y ∈ B then Roots.height H h a r ⟨y, hy⟩ else 0
  have he (r : ℝ) (y : B) : f r y = Roots.height H h a r y := dite_eq_left y.prop
  have hgr (r : ℝ) (hr : r ∈ R) :
      sectionGraph B (f r) = region (tower s D t) (Fin.snoc x r) := by
    ext w
    rw [tower_mem, Fin.init_snoc, Fin.snoc_last]
    change (Fin.init w ∈ B ∧ _) ↔ (Fin.init w ∈ B ∧ _)
    refine and_congr_right fun hy => ?_
    let y : B := ⟨Fin.init w, hy⟩
    change w (Fin.last n) = f r y ↔ profile P x r y (w (Fin.last n))
    rw [he]
    constructor
    · intro hh
      rw [hh]
      exact Roots.height_profile H h a r y
    · exact fun hh => Roots.height_eq H h a hr (y := y) hh
  have hf (r : ℝ) (hr : r ∈ R) : SectionOn B (f r) := by
    constructor
    · apply continuousOn_iff_continuous_domRestrict.mpr
      rw [show B.domRestrict (f r) = Roots.height H h a r from funext (he r)]
      exact Roots.height_continuous H h a hr
    · rw [hgr r hr]
      exact ⟨_, _, signRegion_cost (tower s D t) (Fin.snoc x r) id⟩
  have ho (y : RealSpace n) (hy : y ∈ B) : MonotoneOn (fun r => f r y) R := by
    intro r hr s hs hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · change f r y ≤ f s y
      rw [he r ⟨y, hy⟩, he s ⟨y, hy⟩]
      exact ((Roots.ordered H h a hr (Roots.height_profile H h a s ⟨y, hy⟩)).1 hlt).le
  by_cases hu : u ∈ R
  · have hz : region (tower s D t) z = sectionGraph B (f u) := by
      rw [hgr u hu, show Fin.snoc x u = z from Fin.snoc_init_self z]
    rw [hz]
    exact .graph (hf u hu)
  let L := R.filter (fun r => r < u)
  let U := R.filter (fun r => u < r)
  have hl : L ⊆ R := Finset.filter_subset _ _
  have hh : U ⊆ R := Finset.filter_subset _ _
  obtain ⟨lo, hlo, elo⟩ :=
    lower L f (fun r hr => hf r (hl hr)) (fun y hy => (ho y hy).mono hl)
  obtain ⟨hi, hhi, ehi⟩ :=
    upper U f (fun r hr => hf r (hh hr)) (fun y hy => (ho y hy).mono hh)
  have eqn (y : B) (v : ℝ) :
      profile P x u y v ↔ (∀ g ∈ lo, g y < v) ∧ (∀ g ∈ hi, v < g y) := by
    rw [elo _ y.prop, ehi _ y.prop]
    simp only [L, U, Finset.mem_filter, and_imp, he]
    exact Roots.sector_iff H h a hu y v
  have hz : region (tower s D t) z = band B lo hi := by
    ext w
    rw [tower_mem]
    exact and_congr_right fun hy => eqn ⟨_, hy⟩ _
  rw [hz]
  refine .between hlo hhi ?_
  intro l hl' r hr' y hy
  let p : B := ⟨y, hy⟩
  obtain ⟨v, hv⟩ := H.transport h a p u
  obtain ⟨h₁, h₂⟩ := (eqn p v).mp hv
  exact (h₁ l hl').trans (h₂ r hr')

/-- Every realized sign condition in a cylindrical family is a
cell in the sense of the sharp decomposition theorem. -/
theorem region_isCell {s : Finset (Pol n)} (h : Cylindrical s) (x : RealSpace n) :
    IsCell (region s x) := by
  induction h with
  | point s =>
    have he : region s x = univ := eq_univ_of_forall fun y => by
      rw [Subsingleton.elim y x]
      exact reg_refl _ _
    rw [he]
    exact .start
  | step hs ht hc ih => exact (tower_above hs ht hc x).cell (ih _)

end SharpPeriods.Boxes
