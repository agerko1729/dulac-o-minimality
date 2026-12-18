module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Escape on a level of one lateral modulus

Choose a chamber with two walls in depth and one in the maximum
augmented modulus. If those walls miss the chosen lateral level,
the image covers a whole circle by openness and compactness.
Thus one of four planar projections covers a vertical interval
of known length above the chosen radius.
-/

namespace SharpLN.LateralEscape

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  (f : X → ℂ) (m d : X → ℝ) {a b c r u v : ℝ}

/-- The coordinate is open locally at interior points of this level. -/
def Opens (c r : ℝ) : Prop :=
  ∀ x, m x < c → ‖f x‖ = r → ∀ W ∈ 𝓝 x, f '' W ∈ 𝓝 (f x)

def chamber (a b c : ℝ) : Set X := d ⁻¹' Icc a b ∩ m ⁻¹' Iic c

variable {f m d}

private theorem circle_covered (hf : Continuous f) (hm : Continuous m) (hd : Continuous d)
    (ho : Opens f m c r)
    (hw : ∀ x ∈ chamber m d a b c, ‖f x‖ = r → m x < c ∧ d x ∈ Ioo a b)
    {x : X} (hx : x ∈ chamber m d a b c) (hr : ‖f x‖ = r) :
    Metric.sphere (0 : ℂ) r ⊆ f '' chamber m d a b c := by
  let W := chamber m d a b c
  let S := f '' W
  have he : IsCompact W := ((isClosed_Icc.preimage hd).inter (isClosed_Iic.preimage hm)).isCompact
  have hs : IsClosed S := (he.image hf).isClosed
  have hu : Metric.sphere (0 : ℂ) r ⊆ interior S ∪ Sᶜ := by
    intro y hy
    by_cases h : y ∈ S
    · left
      obtain ⟨z, hz, rfl⟩ := h
      have hz' := mem_sphere_zero_iff_norm.mp hy
      obtain ⟨hc, hl, hh⟩ := hw z hz hz'
      apply mem_interior_iff_mem_nhds.mpr
      apply ho z hc hz'
      exact inter_mem (hd.continuousAt.preimage_mem_nhds (Icc_mem_nhds hl hh))
        (hm.continuousAt.preimage_mem_nhds (Iic_mem_nhds hc))
    · exact Or.inr h
  have hp := isPreconnected_sphere (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num) 0 r
  rcases hp.subset_or_subset isOpen_interior hs.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hu with h | h
  · exact h.trans interior_subset
  · exact (h (mem_sphere_zero_iff_norm.mpr hr) ⟨x, hx, rfl⟩).elim

private theorem circle_im (hr : 1 ≤ r) :
    Ioo 0 1 ⊆ Complex.im '' Metric.sphere (0 : ℂ) r := by
  have h₀ : 0 ∈ Complex.im '' Metric.sphere (0 : ℂ) r :=
    ⟨r, by simp [abs_of_nonneg (zero_le_one.trans hr)], rfl⟩
  have hr' : r ∈ Complex.im '' Metric.sphere (0 : ℂ) r :=
    ⟨(r : ℂ) * Complex.I, by simp [abs_of_nonneg (zero_le_one.trans hr)], by simp⟩
  have hp := isPreconnected_sphere (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num) 0 r
  have hc := (hp.image _ Complex.continuous_im.continuousOn).Icc_subset h₀ hr'
  exact fun _ h => hc ⟨h.1.le, h.2.le.trans hr⟩

/-- Planar projection within a closed depth interval. -/
def proj (f : X → ℂ) (d g : X → ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  (fun x => (‖f x‖, g x)) '' (d ⁻¹' Icc a b)

def above (P : Set (ℝ × ℝ)) (a b : ℝ) : Set ℝ := {r | ∀ t ∈ Ioo a b, (r, t) ∈ P}

theorem obstruction (hf : Continuous f) (hm : Continuous m) (hd : Continuous d)
    (hr : 1 ≤ r) (ho : Opens f m (1 + 5*b) r)
    {x : X} (hx : d x ∈ Icc u v) (hmx : m x ≤ 1 + 3*b) (hrx : ‖f x‖ = r) :
    r ∈ above (proj f d d (u-1/4) u) (u-1/4) u ∨
    r ∈ above (proj f d d v (v+1/4)) v (v+1/4) ∨
    r ∈ above (proj f d m (u-1/4) (v+1/4)) (1+3*b) (1+5*b) ∨
    r ∈ above (proj f d (Complex.im ∘ f) (u-1/4) (v+1/4)) 0 1 := by
  by_cases hlo : r ∈ above (proj f d d (u-1/4) u) (u-1/4) u
  · exact .inl hlo
  right
  by_cases hhi : r ∈ above (proj f d d v (v+1/4)) v (v+1/4)
  · exact .inl hhi
  right
  by_cases hlat : r ∈ above (proj f d m (u-1/4) (v+1/4)) (1+3*b) (1+5*b)
  · exact .inl hlat
  right
  simp only [above, mem_ofPred_eq, not_forall] at hlo hhi hlat
  obtain ⟨a, ha, hgap₁⟩ := hlo
  obtain ⟨e, he, hgap₂⟩ := hhi
  obtain ⟨c, hc, hgap₃⟩ := hlat
  let W := chamber m d a e c
  have hs (z : X) (hz : z ∈ W) : d z ∈ Icc (u-1/4) (v+1/4) :=
    ⟨ha.1.le.trans hz.1.1, hz.1.2.trans he.2.le⟩
  have hw (z : X) (hz : z ∈ W) (h : ‖f z‖ = r) : m z < c ∧ d z ∈ Ioo a e := by
    refine ⟨lt_of_le_of_ne hz.2 ?_, hz.1.1.lt_of_ne ?_, hz.1.2.lt_of_ne ?_⟩
    · exact fun hh => hgap₃ ⟨z, hs z hz, Prod.ext h hh⟩
    · intro hh
      exact hgap₁ ⟨z, Ioo_subset_Icc_self (hh ▸ ha), Prod.ext h hh.symm⟩
    · intro hh
      exact hgap₂ ⟨z, Ioo_subset_Icc_self (hh.symm ▸ he), Prod.ext h hh⟩
  have hx' : x ∈ W := ⟨⟨ha.2.le.trans hx.1, hx.2.trans he.1.le⟩, hmx.trans hc.1.le⟩
  have h := circle_covered hf hm hd (fun z hz => ho z (hz.trans hc.2)) hw hx' hrx
  intro t ht
  obtain ⟨y, hy, ht'⟩ := circle_im hr ht
  obtain ⟨z, hz, rfl⟩ := h hy
  exact ⟨z, hs z hz, Prod.ext (mem_sphere_zero_iff_norm.mp hy) ht'⟩

theorem compact_proj {g : X → ℝ} (hf : Continuous f) (hd : Continuous d) (hg : Continuous g)
    (a b : ℝ) : IsCompact (proj f d g a b) :=
  (isClosed_Icc.preimage hd).isCompact.image (hf.norm.prodMk hg)

private theorem bound_above {P : Set (ℝ × ℝ)} (hp : IsCompact P) (W : Set ℝ) (h : a ≤ b) :
    volume.real (W ∩ above P a b) * (b - a) ≤ volume.real P := by
  have hs : (W ∩ above P a b) ×ˢ Ioo a b ⊆ P := fun _ hx => hx.1.2 _ hx.2
  have ht := measureReal_mono (μ := volume) hs hp.measure_lt_top.ne
  change (volume.prod volume).real ((W ∩ above P a b) ×ˢ Ioo a b) ≤ _ at ht
  rwa [measureReal_prod_prod, Real.volume_real_Ioo_of_le h] at ht

/-- The four images cannot cover enough vertical intervals to
obstruct every radius in the candidate window. -/
theorem missing_radius (hf : Continuous f) (hm : Continuous m) (hd : Continuous d)
    (hb : 0 < b) (ho : ∀ᵐ r : ℝ, Opens f m (1 + 5*b) r)
    (hlo : volume.real (proj f d d (u-1/4) u) ≤ b/12)
    (hhi : volume.real (proj f d d v (v+1/4)) ≤ b/12)
    (hlat : volume.real (proj f d m (u-1/4) (v+1/4)) ≤ b^2/8)
    (him : volume.real (proj f d (Complex.im ∘ f) (u-1/4) (v+1/4)) ≤ b/8) :
    ∃ r ∈ Ioo (1 + 2*b) (1 + 3*b), ∀ x, d x ∈ Icc u v → m x ≤ 1 + 3*b → ‖f x‖ ≠ r := by
  let W := Ioo (1+2*b) (1+3*b)
  let A := W ∩ above (proj f d d (u-1/4) u) (u-1/4) u
  let B := W ∩ above (proj f d d v (v+1/4)) v (v+1/4)
  let C := W ∩ above (proj f d m (u-1/4) (v+1/4)) (1+3*b) (1+5*b)
  let D := W ∩ above (proj f d (Complex.im ∘ f) (u-1/4) (v+1/4)) 0 1
  let E := {r | ¬ Opens f m (1+5*b) r}
  have ha : volume.real A ≤ b / 3 := by
    have h := (bound_above (compact_proj hf hd hd (u-1/4) u) W (by linarith : u-1/4 ≤ u)).trans hlo
    change volume.real A * _ ≤ _ at h
    linarith
  have hh : volume.real B ≤ b / 3 := by
    have h := (bound_above (compact_proj hf hd hd v (v+1/4)) W (by linarith : v ≤ v+1/4)).trans hhi
    change volume.real B * _ ≤ _ at h
    linarith
  have hc : volume.real C ≤ b / 16 := by
    have h := (bound_above (compact_proj hf hd hm (u-1/4) (v+1/4)) W
      (by linarith : 1+3*b ≤ 1+5*b)).trans hlat
    change volume.real C * _ ≤ _ at h
    apply (mul_le_mul_iff_left₀ hb).mp
    nlinarith only [h]
  have hj : volume.real D ≤ b / 8 := by
    have h := (bound_above (compact_proj hf hd (Complex.continuous_im.comp hf) (u-1/4) (v+1/4)) W
      (show (0 : ℝ) ≤ 1 from zero_le_one)).trans him
    change volume.real D * _ ≤ _ at h
    linarith
  have he : volume E = 0 := ae_iff.mp ho
  by_contra! h
  have hs : W = A ∪ (B ∪ (C ∪ (D ∪ (W ∩ E)))) := by
    apply Subset.antisymm
    · intro r hr
      by_cases hz : Opens f m (1+5*b) r
      · obtain ⟨x, h₁, h₂, h₃⟩ := h r hr
        have hr' : 1 ≤ r := by linarith [hr.1]
        rcases obstruction hf hm hd hr' hz h₁ h₂ h₃ with h' | h' | h' | h'
        · exact .inl ⟨hr, h'⟩
        · exact .inr (.inl ⟨hr, h'⟩)
        · exact .inr (.inr (.inl ⟨hr, h'⟩))
        · exact .inr (.inr (.inr (.inl ⟨hr, h'⟩)))
      · exact .inr (.inr (.inr (.inr ⟨hr, hz⟩)))
    · exact union_subset inter_subset_left (union_subset inter_subset_left
        (union_subset inter_subset_left (union_subset inter_subset_left inter_subset_left)))
  have he' : volume.real (W ∩ E) = 0 := by
    simp only [Measure.real, measure_mono_null inter_subset_right he, ENNReal.toReal_zero]
  have hw : volume.real W = b := by
    unfold W
    rw [Real.volume_real_Ioo_of_le (by linarith)]
    ring
  rw [hs] at hw
  linarith only [hb, hw, he', ha, hh, hc, hj,
    measureReal_union_le (μ := volume) A (B ∪ (C ∪ (D ∪ (W ∩ E)))),
    measureReal_union_le (μ := volume) B (C ∪ (D ∪ (W ∩ E))),
    measureReal_union_le (μ := volume) C (D ∪ (W ∩ E)),
    measureReal_union_le (μ := volume) D (W ∩ E)]

end

end SharpLN.LateralEscape
