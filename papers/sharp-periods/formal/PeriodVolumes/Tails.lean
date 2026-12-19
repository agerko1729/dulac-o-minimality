module

public import PeriodVolumes.Primitive
public import PeriodVolumes.Tiling
public import Mathlib.Analysis.Polynomial.Basic

@[expose] public section

/-!
# Polynomial integrability on finite unions of intervals

An unbounded set with finitely many connected components contains
a left or a right half-line. A nonzero polynomial fails to be
absolutely integrable on either half-line.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Boxes Filter
open scoped Topology ENNReal

namespace Line

variable {N k : ℕ} {S : Set ℝ} {a b : RealSpace N}

theorem Tiling.integrable (h : Tiling S a b) {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f S := by
  obtain ⟨l,hl⟩ := (finite_range a).bddBelow
  obtain ⟨u,hu⟩ := (finite_range b).bddAbove
  refine (hf.integrableOn_Icc (a := l) (b := u)).mono_set ?_
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (h.outside hx)
  exact ⟨(hl (mem_range_self i)).trans hi.1,hi.2.trans (hu (mem_range_self i))⟩

theorem tails (h : ENat.card (ConnectedComponents S) ≤ N) :
    (BddBelow S ∨ ∃ l, Iio l ⊆ S) ∧ (BddAbove S ∨ ∃ u, Ioi u ⊆ S) := by
  classical
  have : Finite (ConnectedComponents S) := by
    rcases finite_or_infinite (ConnectedComponents S) with hf | hi
    · exact hf
    · rw [ENat.card_eq_top_of_infinite] at h
      simp at h
  choose c hc using (ConnectedComponents.surjective_coe (α := S))
  let r (i : ConnectedComponents S) := (c i).val
  obtain ⟨l,hl⟩ := (finite_range r).bddBelow
  obtain ⟨u,hu⟩ := (finite_range r).bddAbove
  have hseg (x : S) :
      Icc x.val (r x) ⊆ S ∧ Icc (r x) x.val ⊆ S := by
    let U := Subtype.val '' connectedComponent x
    have hh : IsConnected U :=
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    have hx : x.val ∈ U := ⟨x,mem_connectedComponent,rfl⟩
    have hy : r x ∈ U := ⟨c x,ConnectedComponents.coe_eq_coe'.mp (hc x),rfl⟩
    have hs : U ⊆ S := by rintro _ ⟨y,_,rfl⟩; exact y.property
    exact ⟨(hh.Icc_subset hx hy).trans hs,(hh.Icc_subset hy hx).trans hs⟩
  constructor
  · by_cases hb : BddBelow S
    · exact .inl hb
    right
    refine ⟨l,fun y hy => ?_⟩
    obtain ⟨x,hx,hxy⟩ := not_bddBelow_iff.mp hb y
    exact (hseg ⟨x,hx⟩).1 ⟨hxy.le,hy.le.trans (hl (mem_range_self _))⟩
  · by_cases hb : BddAbove S
    · exact .inl hb
    right
    refine ⟨u,fun y hy => ?_⟩
    obtain ⟨x,hx,hyx⟩ := not_bddAbove_iff.mp hb y
    exact (hseg ⟨x,hx⟩).2 ⟨(hu (mem_range_self _)).trans hy.le,hyx.le⟩

private theorem infinite_measure {f : ℝ → ℝ} (h : IntegrableOn f S) (hs : MeasurableSet S)
    (hm : volume S = ⊤) {ε : ℝ} (hε : 0 < ε) (hf : ∀ x ∈ S, ε ≤ |f x|) : False := by
  have hc : IntegrableOn (fun _ : ℝ => ε) S := by
    apply h.norm.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem hs] with x hx
    simpa only [Real.norm_eq_abs,abs_of_pos hε] using hf x hx
  simp [hm,hε.ne'] at hc

theorem bounded_of_polynomial {P : Polynomial ℝ} (hp : P ≠ 0)
    (h : ENat.card (ConnectedComponents S) ≤ N) (hi : IntegrableOn (fun x => P.eval x) S) :
    BddBelow S ∧ BddAbove S := by
  have he : ∃ ε : ℝ, 0 < ε ∧ (∀ᶠ x in atBot, ε ≤ |P.eval x|) ∧
      (∀ᶠ x in atTop, ε ≤ |P.eval x|) := by
    by_cases hd : 0 < P.degree
    · exact ⟨1,one_pos,(P.abs_tendsto_atBot hd).eventually_ge_atTop 1,
        (P.abs_tendsto_atTop hd).eventually_ge_atTop 1⟩
    · obtain ⟨a,rfl⟩ : ∃ a, P = Polynomial.C a :=
        ⟨_,Polynomial.eq_C_of_degree_le_zero (le_of_not_gt hd)⟩
      have ha : a ≠ 0 := fun hh => hp (by rw [hh,map_zero])
      exact ⟨|a|,abs_pos.mpr ha,by simp,by simp⟩
  obtain ⟨ε,hε,hl,hu⟩ := he
  obtain ⟨h₁,h₂⟩ := tails h
  constructor
  · rcases h₁ with h₁ | ⟨l,h₁⟩
    · exact h₁
    obtain ⟨r,hr⟩ := eventually_atBot.mp hl
    have ht : Iio (min l r) ⊆ S := (Iio_subset_Iio (min_le_left l r)).trans h₁
    exact (infinite_measure (hi.mono_set ht) measurableSet_Iio (by simp) hε
      (fun x hx => hr x (hx.le.trans (min_le_right _ _)))).elim
  · rcases h₂ with h₂ | ⟨u,h₂⟩
    · exact h₂
    obtain ⟨r,hr⟩ := eventually_atTop.mp hu
    have ht : Ioi (max u r) ⊆ S := (Ioi_subset_Ioi (le_max_left u r)).trans h₂
    exact (infinite_measure (hi.mono_set ht) measurableSet_Ioi (by simp) hε
      (fun x hx => hr x ((le_max_right _ _).trans hx.le))).elim

def differences (p : RPoly (k+1)) (t : RealSpace k) (a b : RealSpace N) :=
  ∑ i, (integrand (primitive p) t (b i) - integrand (primitive p) t (a i))

/-- The criterion also handles exceptional parameters at which
the polynomial vanishes identically on the integration line. -/
theorem integral_iff (h : ENat.card (ConnectedComponents S) ≤ N)
    (p : RPoly (k+1)) (t : RealSpace k) (v : ℝ) :
    (IntegrableOn (integrand p t) S ∧ v = ∫ x in S, integrand p t x) ↔
      ((∀ x, integrand p t x = 0) ∧ v = 0) ∨
      ∃ a b : RealSpace N, Tiling S a b ∧ v = differences p t a b := by
  constructor
  · rintro ⟨hi,rfl⟩
    by_cases hp : slice p t = 0
    · have he : ∀ x, integrand p t x = 0 := by simp [← slice_eval,hp]
      exact .inl ⟨he,by simp only [he,integral_zero]⟩
    right
    rw [← funext (slice_eval p t)] at hi
    obtain ⟨hl,hu⟩ := bounded_of_polynomial hp h hi
    obtain ⟨a,b,hab⟩ := tiling_exists h hl hu
    exact ⟨a,b,hab,hab.integral (continuous_integrand p t) (primitive_deriv p t)⟩
  · rintro (⟨hz,rfl⟩ | ⟨a,b,hab,rfl⟩)
    · rw [funext hz]; simp
    · exact ⟨hab.integrable (continuous_integrand p t),
        (hab.integral (continuous_integrand p t) (primitive_deriv p t)).symm⟩

end Line


end SharpPeriods.Volumes
