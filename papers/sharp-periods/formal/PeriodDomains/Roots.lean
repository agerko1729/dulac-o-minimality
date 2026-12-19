module

public import SharpLN.SectionPivot

@[expose] public section

/-!
# Continuous walls of a lifted sign region

In a derivative-closed list the signs at a real root determine its
height uniquely. This turns local continuation and transport into
a global continuous wall. Sectors are determined by order relative
to these walls, even for polynomials which specialize to zero.
-/

set_option autoImplicit false

noncomputable section

open Set Filter SharpLN.Delineation
open scoped Topology

namespace SharpPeriods.Roots

variable {σ Y : Type*} {P : Finset (Family σ)} {d : ℕ}

theorem transfer (h : Full P d) {x y : σ → ℝ} {s t : ℝ} (hs : s ∈ realRoots P x)
    (ht : profile P x s y t) : t ∈ realRoots P y := by
  obtain ⟨q, hq, h₀, h₁⟩ := h.pivot hs
  refine realRoots_iff.mpr ⟨q, hq, ?_, (ht _ hq).2.mp h₀⟩
  intro he
  have hn := (ht _ (h.der _ hq)).2.not.mp h₁
  apply hn
  rw [show fiber q.derivative y = (fiber q y).derivative from (Polynomial.derivative_map _ _).symm,
    he, Polynomial.derivative_zero, Polynomial.eval_zero]

theorem unique_height (h : Full P d) {x : σ → ℝ} {s t : ℝ} (hs : s ∈ realRoots P x)
    (ht : profile P x s x t) : s = t := by
  have aux (a b : ℝ) (ha : a ∈ realRoots P x) (hb : profile P x a x b) : b ≤ a := by
    by_contra! he
    apply Ioo_infinite he
    refine (realRoots P x).finite_toSet.subset ?_
    intro z hz
    exact transfer h ha (h.interval hb ⟨hz.1.le, hz.2.le⟩)
  exact le_antisymm (aux t s (transfer h hs ht) ht.symm) (aux s t hs ht)

private theorem no_root {x : σ → ℝ} {s t : ℝ}
    (hn : ∀ r ∈ realRoots P x, r < s ∧ r < t ∨ s < r ∧ t < r) :
    profile P x s x t := by
  intro p hp
  by_cases h : fiber p x = 0
  · rw [h, Polynomial.eval_zero, Polynomial.eval_zero]
    exact SignsEq.refl _
  have he (y : ℝ) (hy : y ∈ uIcc s t) : (fiber p x).eval y ≠ 0 := by
    intro hz
    have hh := hn y (realRoots_iff.mpr ⟨p, hp, h, hz⟩)
    simp only [mem_uIcc] at hy
    grind
  refine ⟨?_, iff_of_false (he s left_mem_uIcc) (he t right_mem_uIcc)⟩
  have hc := (fiber p x).continuous.continuousOn (s := uIcc s t)
  constructor
  · intro hs
    by_contra! ht
    obtain ⟨z, hz, heq⟩ := isPreconnected_uIcc.intermediate_value
      right_mem_uIcc left_mem_uIcc hc ⟨ht, hs.le⟩
    exact he _ hz heq
  · intro ht
    by_contra! hs
    obtain ⟨z, hz, heq⟩ := isPreconnected_uIcc.intermediate_value
      left_mem_uIcc right_mem_uIcc hc ⟨hs, ht.le⟩
    exact he _ hz heq

variable [TopologicalSpace Y] [PreconnectedSpace Y] {v : Y → σ → ℝ}
    (H : System P v) (h : Full P d) (x : Y)

/-- For a root of the initial fiber this is the height of that
section everywhere on the connected base. -/
def height (r : ℝ) (y : Y) : ℝ := (H.transport h x y r).choose

theorem height_profile (r : ℝ) (y : Y) : profile P (v x) r (v y) (height H h x r y) :=
  (H.transport h x y r).choose_spec

theorem height_eq {r : ℝ} (hr : r ∈ realRoots P (v x)) {y : Y} {t : ℝ}
    (ht : profile P (v x) r (v y) t) : t = height H h x r y :=
  unique_height h (transfer h hr ht) (ht.symm.trans (height_profile H h x r y))

theorem height_continuous {r : ℝ} (hr : r ∈ realRoots P (v x)) :
    Continuous (height H h x r) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨g, hg, he⟩ := H.lifts y (height H h x r y)
  apply (tendsto_congr' ?_).mp hg
  filter_upwards [he] with z hz
  exact height_eq H h x hr ((height_profile H h x r y).trans hz)

/-- No other transported profile can meet a root section. -/
theorem ordered {r s t : ℝ} (hr : r ∈ realRoots P (v x)) {y : Y}
    (ht : profile P (v x) s (v y) t) :
    (r < s → height H h x r y < t) ∧ (s < r → t < height H h x r y) := by
  let f : Y × ℝ → ℝ := fun z => height H h x r z.1
  let A := lift P v x s
  have hf : ContinuousOn f A := ((height_continuous H h x hr).comp continuous_fst).continuousOn
  have hg : ContinuousOn Prod.snd A := continuous_snd.continuousOn
  have hx : (x,s) ∈ A := profile.refl _ _ _
  have hy : (y,t) ∈ A := ht
  have he : f (x,s) = r := (height_eq H h x hr (profile.refl _ _ _)).symm
  have hn (z : Y × ℝ) (hz : z ∈ A) (heq : f z = z.2) : r = s := by
    change profile P (v x) s (v z.1) z.2 at hz
    rw [← heq] at hz
    exact unique_height h hr ((height_profile H h x r z.1).trans hz.symm)
  have hc := H.preconnected h x s
  constructor
  · intro hlt
    by_contra! hle
    obtain ⟨z, hz, heq⟩ := hc.intermediate_value₂ hx hy hf hg (by rw [he]; exact hlt.le) hle
    exact hlt.ne (hn z hz heq)
  · intro hlt
    by_contra! hle
    obtain ⟨z, hz, heq⟩ := hc.intermediate_value₂ hy hx hf hg hle (by rw [he]; exact hlt.le)
    exact hlt.ne' (hn z hz heq)

theorem sector_iff {s : ℝ} (hs : s ∉ realRoots P (v x)) (y : Y) (t : ℝ) :
    profile P (v x) s (v y) t ↔
      (∀ r ∈ realRoots P (v x), r < s → height H h x r y < t) ∧
      (∀ r ∈ realRoots P (v x), s < r → t < height H h x r y) := by
  constructor
  · exact fun ht => ⟨fun _ hr => (ordered H h x hr ht).1, fun _ hr => (ordered H h x hr ht).2⟩
  · rintro ⟨hl, hu⟩
    obtain ⟨u, hprof⟩ := H.transport h x y s
    refine hprof.trans (no_root ?_)
    intro w hw
    obtain ⟨r, hrev⟩ := H.transport h y x w
    have hr := transfer h hw hrev
    rw [height_eq H h x hr hrev.symm]
    rcases lt_trichotomy r s with hr' | rfl | hr'
    · exact Or.inl ⟨(ordered H h x hr hprof).1 hr', hl _ hr hr'⟩
    · exact (hs hr).elim
    · exact Or.inr ⟨(ordered H h x hr hprof).2 hr', hu _ hr hr'⟩

end SharpPeriods.Roots
