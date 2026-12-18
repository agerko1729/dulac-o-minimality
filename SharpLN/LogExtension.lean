module

public import SharpLN.RefinedRadii
import Mathlib.Tactic.Linarith

/-!
# One cell step with arbitrarily varying logarithmic radii

This result starts with the budget of the actual extended
cell and an existing product chart on its prefix. The only
count needed for the new charts is the ordinary regular
count in dimension one.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Refinement

noncomputable section

open Set Deep Walls

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → Axis}
  {m p k f B N : ℕ} {δ h : ℝ} {C : LN.Cell m}
  (U : FrameChart (product e) (Real.exp h) (C.extend δ).domain (C.extend δ).frame p k)
  (L : Inputs k f B N δ h)

def total (B f N : ℕ) := bound B (required B f N) * (1 + 3 * B)

def nextSize (B f N k : ℕ) := Step.size (limits B N) f (FrameChart.format (size B) k)

theorem total_primrec : Primrec (fun x : (ℕ × ℕ) × ℕ => total x.1.1 x.1.2 x.2) :=
  Primrec.nat_mul.comp (bound_primrec.comp (Primrec.fst.comp .fst) required_primrec)
    (Primrec.nat_add.comp (.const _) (Primrec.nat_mul.comp (.const _) (Primrec.fst.comp .fst)))

theorem nextSize_primrec : Primrec (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
    nextSize x.1.1 x.1.2 x.2.1 x.2.2) :=
  FrameChart.format_primrec.comp
    (Step.elementary_primrec.comp (Primrec.nat_add.comp (size_primrec.comp (Primrec.fst.comp .fst))
      (slopeBound_primrec.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))) (Primrec.snd.comp .fst))
    (FrameChart.format_primrec.comp (size_primrec.comp (Primrec.fst.comp .fst)) (Primrec.snd.comp .snd))

include L in
theorem Inputs.slack : 0 < LN.tolerance f ∧ 4 * LN.tolerance f ≤ -Real.log δ := by
  have hf : 0 < (f : ℝ) := Nat.cast_pos.mpr L.fpos
  have he : 1 / (f : ℝ) ≤ 1 - δ := (div_le_iff₀ hf).mpr (by
    simpa [mul_comm] using (div_le_iff₀ (sub_pos.mpr L.extension)).mp L.charged)
  have htol : 4 * LN.tolerance f < 1 / (f : ℝ) := by
    rw [LN.tolerance, ← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) hf]
    linarith
  exact ⟨by unfold LN.tolerance; positivity, by linarith [Real.log_le_sub_one_of_pos L.origin]⟩

variable (T : Box e (required B f N))

abbrev rank := logs (axes T)

abbrev Piece := Patch (rank T) (Walls.bound (rank T) (slopeBound B N))

abbrev New := Step.Next (ordinary (axes T)) (rank T)

def newAxes (X : Piece T) : New T → Axis := Sum.elim (fun _ => none) (fun i => some (X.domain.edges i))

def newMargin (h : ℝ) := margin (rank T) (slopeBound B N) (h / 2) (LN.tolerance f)

omit [DecidableEq ι] in
theorem newSource (X : Piece T) : product (newAxes T X) = Step.domain X (ordinary (axes T)) := by
  have he : (product (newAxes T X)).euler = (Step.domain X (ordinary (axes T))).euler := by
    ext i
    cases i <;> simp [newAxes, Step.domain, Chart.product, logarithmic]
  have hi : (product (newAxes T X)).inner = (Step.domain X (ordinary (axes T))).inner := by
    funext i; cases i <;> rfl
  generalize product (newAxes T X) = P at he hi ⊢
  generalize Step.domain X (ordinary (axes T)) = Q at he hi ⊢
  cases P; cases Q; cases he; cases hi; rfl

include U L in
theorem newBounds :
    0 < newMargin T h ∧ newMargin T h ≤ 1 ∧ Real.exp (newMargin T h) ≤ 2 ∧
      1 / newMargin T h ≤ (nextSize B f N k : ℝ) := by
  have K := limits_apply U L T
  obtain ⟨h₁, h₂, _⟩ := margin_bounds (n := rank T) (Int.natCast_nonneg (slopeBound B N))
    K.positive L.slack.1
  have hd : newMargin T h ≤ h := h₂.le.trans (half_le_self L.positive.le)
  have hs : rank T ≤ limits B N := by unfold rank; have := K.dimension; omega
  refine ⟨h₁, hd.trans L.bound, (Real.exp_le_exp.mpr hd).trans L.buffer, ?_⟩
  have hb := inverse_margin K.positive L.fpos K.gap hs K.slope K.format
  refine hb.trans (Nat.cast_le.mpr ?_)
  unfold nextSize Step.size
  exact (Step.elementary_bounds _ _).2.2.1.trans
    ((Nat.le_add_right _ _).trans (FrameChart.format_bounds _ _).1)

variable (R : Radii m)

abbrev NewFrame (X : Piece T) :=
  FrameChart (product (newAxes T X)) (Real.exp (newMargin T h))
    ((C.snoc R.fiber).extend δ).domain ((C.snoc R.fiber).extend δ).frame
    (Fintype.card (New T) + (Fintype.card (ι ⊕ ι) + p)) (nextSize B f N k)

theorem pieces (ho : (C.snoc R.fiber).orderedOnExtension δ)
    {t : ℕ} (ht : ((C.snoc R.fiber).extend δ).budget t) (ht' : t ≤ f) :
    ∃ D : Labels (rank T) → Piece T,
      (∀ i, Step.Admissible (refined U L T) (D i) R f) ∧
      (∀ i, ∃ W : NewFrame (C := C) (δ := δ) (h := h) (p := p) (k := k) T R (D i),
        W.map = Step.map (refined U L T) (D i)) ∧
      (∀ z ∈ (Step.source _ (edges (axes T))).K 1, ∀ y, R.fiber.contains ((refined U L T).map z) y →
        ∃ i, Fin.snoc ((refined U L T).map z) y ∈ Step.map (refined U L T) (D i) ''
          (product (newAxes T (D i))).K 1) ∧
      (∀ a x, base (MonomialChart.positive x) ∈ (logarithmic (edges (axes T))).K 1 →
        R.fiber.contains (Step.parameterized (refined U L T) a (base (MonomialChart.positive x)))
          (MonomialChart.positive x none) →
        ∃ i v, MonomialChart.positive v ∈ (D i).domain.product.K 1 ∧
          (D i).coords.map (MonomialChart.positive v) = MonomialChart.positive x) := by
  obtain ⟨A⟩ := walls U L T R ho ht ht'
  let K := limits_apply U L T
  obtain ⟨D, hm, hc, hr⟩ := A.charts (Int.natCast_nonneg _) L.origin K.positive L.slack.1 L.slack.2
  have ha (i) : Step.Admissible (refined U L T) (D i) R f := hm i
  refine ⟨D, ha, ?_, ?_, hr⟩
  · intro i
    unfold NewFrame
    rw [newSource]
    exact (ha i).chart K L.fpos ht ht'
  · intro z hz y hy
    have hb := (Mixed.mem_K _ _ z).mp hz
    let u : Step.Param (ordinary (axes T)) (h / 2) :=
      ⟨Mixed.ordinary z, fun i => (hb.1 i).trans_lt (Real.one_lt_exp_iff.mpr K.positive)⟩
    let w := Mixed.tail (Step.extend z y)
    have he : base w = Mixed.tail z := rfl
    have hw : R.fiber.contains (Step.parameterized (refined U L T) u (base w)) (w none) := by
      change R.fiber.contains ((refined U L T).map (Mixed.join (Mixed.ordinary z) (Mixed.tail z))) y
      rwa [Mixed.join_eq]
    obtain ⟨i, v, hv, hi'⟩ := hc u w (he.symm ▸ hb.2) hw
    refine ⟨i, ?_⟩
    rw [newSource]
    refine ⟨Mixed.join (Mixed.ordinary z) v, (Mixed.mem_K _ _ _).mpr ⟨hb.1, hv⟩, ?_⟩
    have hj : Mixed.join (Mixed.ordinary z) w = Step.extend z y := Mixed.join_eq (Step.extend z y)
    simp only [Step.map, Function.comp_apply, Mixed.apply, Mixed.tail_join, Mixed.ordinary_join,
      hi', hj, Step.continuation, Step.restrict_extend]
    rfl

theorem piece_regular
    (hu : ∀ x ∈ (product e).P (Real.exp h), Function.Bijective (fderiv ℂ U.map x))
    {X : Piece T} (ha : Step.Admissible (refined U L T) X R f)
    {z} (hz : z ∈ (product (newAxes T X)).P (Real.exp (newMargin T h))) :
    Function.Bijective (fderiv ℂ (Step.map (refined U L T) X) z) := by
  rw [newSource] at hz
  exact ha.regular (limits_apply U L T) L.fpos (fun _ h => refined_regular U L T hu h) hz

/-- At most `total B f N` charts cover over the whole of an
old counting product. Ordinary centers and Euler centers
can also be chosen on the real part. -/
theorem extension (ho : (C.snoc R.fiber).orderedOnExtension δ)
    {t : ℕ} (ht : ((C.snoc R.fiber).extend δ).budget t) (ht' : t ≤ f)
    (V : ι → Set ℂ) (hV : ∀ i, V i ⊆ count (e i)) :
    ∃ (S : Finset (Box e (required B f N))) (X : ∀ T : S, Labels (rank T.val) → Piece T.val),
      Fintype.card (Σ T : S, Labels (rank T.val)) ≤ total B f N ∧
      ((∀ i z, z ∈ V i → realAt (e i) z) → ∀ T : S, ∀ i, (T.val i).real) ∧
      (∀ (T : S) (i : Labels (rank T.val)), Step.Admissible (refined U L T.val) (X T i) R f) ∧
      (∀ (T : S) (i : Labels (rank T.val)), ∃ W : NewFrame (C := C) (δ := δ) (h := h) (p := p) (k := k) T.val R (X T i),
        W.map = Step.map (refined U L T.val) (X T i)) ∧
      (∀ x ∈ univ.pi V, ∃ T : S, ∃ z ∈ (product (axes T.val)).K 1, apply T.val (ratio B f N) z = x) ∧
      (∀ T : S, ∀ a x, base (MonomialChart.positive x) ∈ (logarithmic (edges (axes T.val))).K 1 →
        R.fiber.contains (Step.parameterized (refined U L T.val) a (base (MonomialChart.positive x)))
          (MonomialChart.positive x none) →
        ∃ i : Labels (rank T.val), ∃ v, MonomialChart.positive v ∈ (X T i).domain.product.K 1 ∧
          (X T i).coords.map (MonomialChart.positive v) = MonomialChart.positive x) ∧
      (∀ x ∈ univ.pi V, ∀ y, R.fiber.contains (U.map x) y →
        ∃ (T : S) (i : Labels (rank T.val)), Fin.snoc (U.map x) y ∈ Step.map (refined U L T.val) (X T i) ''
          (product (newAxes T.val (X T i))).K 1) := by
  classical
  let D := required B f N
  have hb := U.chain.dim_le.trans L.bounds.1
  obtain ⟨S, hs, hs', hv⟩ := boxes (L := D) (show 2 ≤ mesh B D by unfold mesh; omega) V hV
  have hc : S.card ≤ bound B D := hs.trans
    (Nat.pow_le_pow_right (show 0 < cost D (mesh B D) by unfold cost; omega) hb)
  choose X hX hW hcov hp using fun T : S => pieces U L T.val R ho ht ht'
  refine ⟨S, X, ?_, fun h T => hs' h T.val T.property, hX, hW, ?_, hp, ?_⟩
  · rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _T : S, (1 + 3 * B) := Finset.sum_le_sum fun T _ => by
        rw [label_count]
        have he := dimension (axes T.val)
        unfold rank
        omega
      _ = S.card * (1 + 3 * B) := by simp
      _ ≤ total B f N := Nat.mul_le_mul_right _ hc
  · intro x hx
    obtain ⟨T, hT, z, hz, he⟩ := hv x hx
    exact ⟨⟨T, hT⟩, z, hz, he⟩
  · intro x hx y hy
    obtain ⟨T, hT, z, hz, he⟩ := hv x hx
    let E := relabel (axes T)
    have hK := (E.counting (E.inv z)).mp (by rwa [Relabel.map_inv])
    have hw : (refined U L T).map (E.inv z) = U.map x := by
      rw [refined_eq, E.map_inv]; exact congrArg U.map he
    obtain ⟨i, hi⟩ := hcov ⟨T, hT⟩ (E.inv z) hK y (hw.symm ▸ hy)
    exact ⟨⟨T, hT⟩, i, hw ▸ hi⟩

theorem refined_injective
    (hu : ∀ x ∈ (product e).P (Real.exp h), Function.Injective (fderiv ℂ U.map x))
    {x} (hx : x ∈ (Step.source (ordinary (axes T)) (edges (axes T))).P (Real.exp (h / 2))) :
    Function.Injective (fderiv ℂ (refined U L T).map x) := by
  let K := (refineBudget U L).1
  let Y := chart T K (Real.exp_lt_exp.mpr (half_lt_self L.positive))
  let E := relabel (axes T)
  have hz := (E.buffer x).mpr hx
  have hy := Y.into hz
  change Function.Injective (fderiv ℂ ((U.map ∘ Y.map) ∘ E.map) x)
  rw [fderiv_comp _ ((U.diff hy).comp _ (Y.diff hz)) E.map.differentiableAt,
    fderiv_comp _ (U.diff hy) (Y.diff hz), E.map.fderiv]
  exact ((hu _ hy).comp (regular T K.positive _).1).comp E.bijective.1

theorem piece_injective
    (hu : ∀ x ∈ (product e).P (Real.exp h), Function.Injective (fderiv ℂ U.map x))
    {X : Piece T} (ha : Step.Admissible (refined U L T) X R f)
    {z} (hz : z ∈ (product (newAxes T X)).P (Real.exp (newMargin T h))) :
    Function.Injective (fderiv ℂ (Step.map (refined U L T) X) z) := by
  rw [newSource] at hz
  let V := refined U L T
  have hb := (ha.into (limits_apply U L T) L.fpos hz).1
  have hi := refined_injective U L T hu hb
  obtain ⟨Q, hQ, hq⟩ := Step.continuation_derivative (U := V) _ hb
  have hQi : Function.Injective Q := by
    intro x y h
    rw [hq, hq] at h
    have h₁ : Step.restrict x = Step.restrict y := hi (by simpa using congrArg Fin.init h)
    have h₂ : x (.inr none) = y (.inr none) := by simpa using congrFun h (Fin.last m)
    rw [← Step.extend_restrict x, h₁, h₂, Step.extend_restrict]
  have ht := ((Mixed.mem_P _ _ z).mp hz).2
  have hn (i) := Product.nonzero ht (Finset.mem_univ i)
  obtain ⟨K, hK, _⟩ := Mixed.derivative X.coords hn
  rw [Step.map, fderiv_comp z hQ.differentiableAt hK.differentiableAt, hQ.fderiv]
  exact hQi.comp (Mixed.regular X.coords X.injective hn).1

end

end SharpLN.Annular.Refinement
