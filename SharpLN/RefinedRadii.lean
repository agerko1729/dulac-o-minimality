module

public import SharpLN.RadiusCharts
public import SharpLN.RefinementCosts
public import SharpLN.RefinementIndex
import Mathlib.Tactic.Linarith

/-!
# Affine walls from the original radius data

On a refined box, approximation is derived for every
nonvanishing output on the extended cell. The two extended
radii may use different input chains.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Refinement

noncomputable section

open Set Deep Walls

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → Axis}
  {m p k f B N : ℕ} {δ h : ℝ} {C : LN.Cell m}

def required (B f N : ℕ) := depthBound B f (slopeBound B N)

theorem required_primrec : Primrec (fun x : (ℕ × ℕ) × ℕ => required x.1.1 x.1.2 x.2) :=
  by
    let H := fun x : (ℕ × ℕ) × ℕ => (x.1, slopeBound x.1.1 x.2)
    have hH : Primrec H := Primrec.fst.pair (slopeBound_primrec.comp (Primrec.fst.comp .fst) .snd)
    exact (depthBound_primrec.comp hH).of_eq (fun _ => rfl)

/-- The original frame budget is `k`. The ordinary count
applies at the format of the one-variable restrictions of
the pulled-back radius chains. -/
structure Inputs (k f B N : ℕ) (δ h : ℝ) : Prop where
  origin : 0 < δ
  extension : δ < 1
  charged : 1 / (1 - δ) ≤ f
  positive : 0 < h
  bound : h ≤ 1
  buffer : Real.exp h ≤ 2
  gap : 1 / h ≤ B
  pull : FrameChart.format k f ≤ B
  ordinary : ∀ t, RegularCounts 1 0 (FrameChart.format B (FrameChart.format k f)) B t → t ≤ N

variable (U : FrameChart (product e) (Real.exp h) (C.extend δ).domain (C.extend δ).frame p k)
  (L : Inputs k f B N δ h)

include L in
theorem Inputs.fpos : 0 < f := by
  have he := L.extension
  exact Nat.cast_pos.mp ((show 0 < 1 / (1 - δ) by positivity).trans_le L.charged)

include L in
theorem Inputs.bounds : k ≤ B ∧ f ≤ B := by
  have := (FrameChart.format_bounds k f).1
  have := L.pull
  omega

include L in
theorem Inputs.required : 1 ≤ Refinement.required B f N := by
  have ht := (depth_estimates B f (slopeBound B N) L.fpos).1
  unfold Refinement.required
  exact_mod_cast (show (1 : ℝ) ≤ depthBound B f (slopeBound B N) by linarith)

def ratio (B f N : ℕ) := scale (mesh B (required B f N))

include U L in
theorem refineBudget : Budget ι (required B f N) (ratio B f N) (Real.exp (h / 2)) (h / 2) (size B) ∧
    8 * ratio B f N ≤ 1 / (required B f N : ℝ) ∧ 1 / (h / 2) ≤ (size B : ℝ) :=
  budget L.required (U.chain.dim_le.trans L.bounds.1) L.positive L.bound L.buffer L.gap

variable (T : Box e (required B f N))

def refined : Step.Prefix (ordinary (axes T)) (edges (axes T)) (h / 2) C δ
    (Fintype.card (ι ⊕ ι) + p) (FrameChart.format (size B) k) :=
  (relabel (axes T)).chart ((chart T (refineBudget U L).1 (Real.exp_lt_exp.mpr
    (half_lt_self L.positive))).thenMap U)

theorem refined_eq (x) : (refined U L T).map x = U.map (apply T (ratio B f N) ((relabel (axes T)).map x)) :=
  rfl

theorem approximation {r : LN.Space m → ℂ} {c t : ℕ}
    (hc : LN.FunctionBudget (C.extend δ) c r t) (ht : t ≤ f)
    (hn : ∀ z ∈ (C.extend δ).domain, r z ≠ 0) :
    ∃ W : Wall (logs (axes T)), (∀ j, |W.slope j| ≤ slopeBound B N) ∧
      ∀ a z, z ∈ (logarithmic (edges (axes T))).P (Real.exp (h / 2)) →
        |Real.log ‖r (Step.parameterized (refined U L T) a z)‖ - W.eval (-MonomialChart.logs z)| <
          LN.tolerance f := by
  obtain ⟨q, G, H, hd, _, he⟩ := LN.FunctionBudget.on_product U hc ht L.origin L.extension L.charged
  obtain ⟨K, hs, _⟩ := refineBudget U L
  have hneq (z) (hz : z ∈ (product e).P (Real.exp h)) : onGraph H G.val z ≠ 0 := by
    rw [← he z hz]; exact hn _ (U.into hz)
  have hu : Real.exp h ≤ (B : ℝ) :=
    L.buffer.trans (by exact_mod_cast U.chain.format_ge.trans L.bounds.1)
  obtain ⟨u, b, hb, h₀, hval⟩ := data T G H L.positive L.bound L.gap hu L.pull L.fpos
    (hd.trans L.bounds.2) hneq L.ordinary rfl K.positive hs K.outer K.inner K.log_le K.buffer_le
  refine ⟨wall (axes T) u b, fun j => hb _, ?_⟩
  intro a z hz
  let x := Mixed.join a.val z
  have hx : x ∈ (Step.source _ (edges (axes T))).P (Real.exp (h / 2)) :=
    (Mixed.mem_P _ _ _).mpr ⟨a.property, hz⟩
  have hv := ((relabel (axes T)).buffer x).mpr hx
  have hy := (chart T K (Real.exp_lt_exp.mpr (half_lt_self L.positive))).into hv
  have ht := hval _ hv
  rw [← wall_eval (axes T) h₀ b x] at ht
  unfold Step.parameterized
  change apply T (ratio B f N) ((relabel (axes T)).map (Mixed.join a.val z)) ∈
    (product e).P (Real.exp h) at hy
  rw [refined_eq, he _ hy]
  exact ht

/-- Both log walls of §5.4 from the original cell charge.
When there is no inner wall, we reuse the upper coefficients. -/
theorem walls (R : Radii m) (ho : (C.snoc R.fiber).orderedOnExtension δ)
    {t : ℕ} (ht : ((C.snoc R.fiber).extend δ).budget t) (ht' : t ≤ f) :
    Nonempty (Approximation R (edges (axes T)) (Step.parameterized (refined U L T))
      (slopeBound B N) δ (h / 2) (LN.tolerance f)) := by
  have hδ : (δ : ℂ) ≠ 0 := by exact_mod_cast L.origin.ne'
  obtain ⟨c, _, _, ⟨o, ho', houter⟩, hinner⟩ := R.budgets ht ht'
  obtain ⟨O, hO, he⟩ := approximation U L T houter ho'
    (fun z hz => div_ne_zero (norm_pos_iff.mp (R.ordered (ho.2 z hz)).1) hδ)
  have hord (a : Step.Param (ordinary (axes T)) (h / 2)) (z)
      (hz : z ∈ (logarithmic (edges (axes T))).P (Real.exp (h / 2))) :
      R.fiber.orderedAt (Step.parameterized (refined U L T) a z) :=
    ho.2 _ ((refined U L T).into ((Mixed.mem_P _ _ _).mpr ⟨a.property, hz⟩))
  by_cases ha : R.annulus
  · obtain ⟨i, hi, hI⟩ := hinner ha
    obtain ⟨I, hI, hi⟩ := approximation U L T hI hi
      (fun z hz => mul_ne_zero hδ (norm_pos_iff.mp ((R.ordered (ho.2 z hz)).2 ha).1))
    exact ⟨⟨O, I, hO, hI, hord, he, fun _ => hi⟩⟩
  · exact ⟨⟨O, O, hO, hO, hord, he, fun h => (ha h).elim⟩⟩

theorem refined_regular
    (hu : ∀ x ∈ (product e).P (Real.exp h), Function.Bijective (fderiv ℂ U.map x))
    {x} (hx : x ∈ (Step.source (ordinary (axes T)) (edges (axes T))).P (Real.exp (h / 2))) :
    Function.Bijective (fderiv ℂ (refined U L T).map x) := by
  let K := (refineBudget U L).1
  let Y := chart T K (Real.exp_lt_exp.mpr (half_lt_self L.positive))
  let E := relabel (axes T)
  have hz := (E.buffer x).mpr hx
  have hy := Y.into hz
  change Function.Bijective (fderiv ℂ ((U.map ∘ Y.map) ∘ E.map) x)
  rw [fderiv_comp _ ((U.diff hy).comp _ (Y.diff hz)) E.map.differentiableAt,
    fderiv_comp _ (U.diff hy) (Y.diff hz), E.map.fderiv]
  exact ((hu _ hy).comp (regular T K.positive _)).comp E.bijective

def limits (B N : ℕ) := size B + slopeBound B N

include U L in
theorem limits_apply : Step.Limits (ordinary (axes T)) (logs (axes T))
    (slopeBound B N) (limits B N) f (h / 2) := by
  obtain ⟨K, _, hg⟩ := refineBudget U L
  have hf := L.bounds.2
  have hk := U.chain.dim_le.trans L.bounds.1
  have hb : size B ≤ limits B N := Nat.le_add_right _ _
  refine ⟨?_, Nat.le_add_left _ _, ?_, K.margin, hg.trans (Nat.cast_le.mpr hb),
    K.target.trans (Nat.cast_le.mpr hb)⟩
  · rw [dimension]; unfold size at hb; omega
  · unfold size at hb; omega

end

end SharpLN.Annular.Refinement
