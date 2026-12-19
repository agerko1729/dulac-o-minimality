module

public import SharpLN.MixedProducts
public import SharpLN.VariableProducts
public import SharpLN.NormalizationCosts
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Differential data for one variable-radius step

Keep the ordinary variables of the prefix, substitute the
monomial maps, compose the frame matrices and add the new
logarithmic coordinate. The input approximations are on the
enlarged prefix. The format of the original graph supplies
both the slack and the bound on the last image coordinate.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Walls.Step

noncomputable section

open Annular Mixed MonomialChart

variable {a n m M f B p k : ℕ} {δ h : ℝ} {R : Radii m} {C : LN.Cell m}
  {e : Edges n}

abbrev Prior (a n : ℕ) := Vars a (Fin n)
abbrev Next (a n : ℕ) := Vars a (Index n)
abbrev Param (a : ℕ) (h : ℝ) := {u : Fin a → ℂ // ∀ i, ‖u i‖ < Real.exp h}

instance : Nonempty (Param a h) := ⟨⟨0, fun _ => by simpa using Real.exp_pos h⟩⟩

def includeBase : Prior a n → Next a n
  | .inl i => .inl i
  | .inr i => .inr (some i)

def restrict (z : Next a n → ℂ) : Prior a n → ℂ := z ∘ includeBase

theorem restrict_join (z : Next a n → ℂ) : restrict z = join (ordinary z) (base (tail z)) := by
  funext i; cases i <;> rfl

def extend (z : Prior a n → ℂ) (t : ℂ) : Next a n → ℂ
  | .inl i => z (.inl i)
  | .inr (some j) => z (.inr j)
  | .inr none => t

@[simp] theorem restrict_extend (z : Prior a n → ℂ) (t : ℂ) : restrict (extend z t) = z := by
  funext i; cases i <;> rfl

@[simp] theorem extend_restrict (z : Next a n → ℂ) : extend (restrict z) (z (.inr none)) = z := by
  funext i; rcases i with i | (_ | i) <;> rfl

def source (a : ℕ) (e : Edges n) := product a (logarithmic e)

abbrev Prefix (a : ℕ) (e : Edges n) (h : ℝ) (C : LN.Cell m) (δ : ℝ) (p k : ℕ) :=
  FrameChart (source a e) (Real.exp h) (C.extend δ).domain (C.extend δ).frame p k

variable (U : Prefix a e h C δ p k) (D : Patch n (bound n M))

def parameterized (u : Param a h) (z : Fin n → ℂ) := U.map (join u.val z)

def continuation (w : Next a n → ℂ) : LN.Space (m + 1) :=
  Fin.snoc (U.map (restrict w)) (w (.inr none))

def map := continuation U ∘ Mixed.apply D.coords

def interval (n M : ℕ) (h : ℝ) (f : ℕ) := Real.exp (margin n M h (LN.tolerance f))

def domain (a : ℕ) := product a D.domain.product

/-- A simultaneous bound for the elementary substitution. -/
def elementary (B f : ℕ) :=
  2 + B + gapBound B + LN.outputBound f + 10 * (B + 1) * (B + 1)

theorem elementary_primrec : Primrec₂ elementary :=
  (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (.const _) .fst) (gapBound_primrec.comp .fst))
      (LN.outputBound_primrec.comp .snd))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const _) (Primrec.succ.comp .fst))
      (Primrec.succ.comp .fst))).to₂

theorem elementary_bounds (B f : ℕ) :
    2 ≤ elementary B f ∧ B + 1 ≤ elementary B f ∧ gapBound B ≤ elementary B f ∧
    LN.outputBound f ≤ elementary B f ∧ 10 * (B + 1) * (B + 1) ≤ elementary B f := by
  unfold elementary
  omega

def size (B f k : ℕ) := FrameChart.format (elementary B f) k

/-- Input budget after refining the prefix. -/
structure Limits (a n M B f : ℕ) (h : ℝ) : Prop where
  dimension : a + n ≤ B
  slope : M ≤ B
  format : f ≤ B
  positive : 0 < h
  gap : 1 / h ≤ B
  enlarged : Real.exp h ≤ B

/-- The geometric output of `Approximation.charts` on one patch. -/
def Admissible (R : Radii m) (f : ℕ) : Prop :=
  ∀ z ∈ D.domain.product.P (interval n M h f),
    let w := D.coords.map z
    base w ∈ (logarithmic e).P (Real.exp h) ∧
      ∀ u, (R.fiber.extend δ).contains (parameterized U u (base w)) (w none)

variable {U D}

theorem Limits.lt {f : ℕ} (L : Limits a n M B f h) (hf : 0 < f) :
    interval n M h f < Real.exp h :=
  Real.exp_lt_exp.mpr (margin_bounds (Int.natCast_nonneg M) L.positive
    (show 0 < LN.tolerance f by unfold LN.tolerance; positivity)).2.1

theorem Admissible.into (A : Admissible U D R f) (L : Limits a n M B f h) (hf : 0 < f)
    {z : Next a n → ℂ} (hz : z ∈ (domain D a).P (interval n M h f)) :
    restrict (Mixed.apply D.coords z) ∈ (source a e).P (Real.exp h) ∧
      map U D z ∈ ((C.snoc R.fiber).extend δ).domain := by
  obtain ⟨ho, ht⟩ := (mem_P _ _ z).mp hz
  let u : Param a h := ⟨ordinary z, fun i => (ho i).trans (L.lt hf)⟩
  have hm := A _ ht
  have he : restrict (Mixed.apply D.coords z) = join u.val (base (D.coords.map (tail z))) :=
    restrict_join _
  have h₁ : restrict (Mixed.apply D.coords z) ∈ (source a e).P (Real.exp h) := by
    rw [he]
    exact (mem_P _ _ _).mpr ⟨u.property, hm.1⟩
  refine ⟨h₁, ?_⟩
  simp only [map, Function.comp_apply, continuation, LN.Cell.extend, LN.Cell.domain,
    Set.mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
  refine ⟨U.into h₁, ?_⟩
  rw [he]
  exact hm.2 u

theorem Admissible.budget (A : Admissible U D R f) (L : Limits a n M B f h) (hf : 0 < f)
    {c : ℕ} (hc : ((C.snoc R.fiber).extend δ).budget c) (hc' : c ≤ f) :
    D.coords.Budget D.domain.product (interval n M h f) (elementary B f) := by
  obtain ⟨hs, hb, hg, hv, he⟩ := elementary_bounds B f
  have hn : n ≤ B := by have := L.dimension; omega
  obtain ⟨hl, hgap⟩ := annular_gap L.positive hf L.gap hn L.slope L.format
  refine ⟨fun _ => Finset.mem_univ _, by simpa using (show n + 1 ≤ elementary B f by omega),
    hl, hgap.trans (Nat.cast_le.mpr hg), hs, ?_, ?_⟩
  · intro i j
    refine (D.bounded i j).trans ?_
    have hm := L.slope
    have hmax : 10 * (n + 1) * (M + 1) ≤ 10 * (B + 1) * (B + 1) := by gcongr
    unfold bound
    exact_mod_cast hmax.trans he
  · intro z hz i
    cases i with
    | some j =>
      exact (((A _ hz).1.1 j).le.trans L.enlarged).trans (Nat.cast_le.mpr (by omega))
    | none =>
      let w := join (0 : Fin a → ℂ) z
      have hw : w ∈ (domain D a).P (interval n M h f) := by
        apply (mem_P _ _ _).mpr
        exact ⟨fun _ => by simp [w, interval, Real.exp_pos], hz⟩
      have hm := LN.Cell.coordinate_bound hc hc' (A.into L hf hw).2 (Fin.last m)
      simpa [map, continuation, Mixed.apply, w, join, tail] using hm.trans (Nat.cast_le.mpr hv)

/-- The map of a patch lands in the old enlarged product, to
which the old chart and its multiplier equations apply. -/
theorem Admissible.chart (A : Admissible U D R f) (L : Limits a n M B f h) (hf : 0 < f)
    {c : ℕ} (hc : ((C.snoc R.fiber).extend δ).budget c) (hc' : c ≤ f) :
    ∃ T : FrameChart (domain D a) (interval n M h f)
      ((C.snoc R.fiber).extend δ).domain ((C.snoc R.fiber).extend δ).frame
      (Fintype.card (Next a n) + p) (size B f k), T.map = map U D := by
  let b := elementary B f
  let j : Next a n := .inr none
  let H := A.budget L hf hc hc'
  have hd : a + Fintype.card (Index n) ≤ b := by
    simp only [Fintype.card_option, Fintype.card_fin]
    have := L.dimension
    have := (elementary_bounds B f).2.1
    unfold b
    omega
  have hl : interval n M h f ≤ b := ((L.lt hf).le.trans L.enlarged).trans
    (Nat.cast_le.mpr (show B ≤ b from (Nat.le_succ _).trans (elementary_bounds _ _).2.1))
  let X : FrameChart (domain D a) (interval n M h f) ((source a e).P (Real.exp h))
      (source a e).frame (Fintype.card (Next a n)) b :=
    Mixed.chart D.coords H hd hl includeBase (fun _ hz => (A.into L hf hz).1) (by
      intro z _ i
      cases i <;> simp [source, Product.frame, includeBase, weight, logarithmic])
  let Y := X.thenMap U
  let q := Fin.castAdd p (numbering _ j)
  let r := fun i : Next a n => (MvPolynomial.C (coeff D.coords i j) :
    Poly (Next a n) (Fintype.card (Next a n) + p))
  have hy (z) : Y.map z = U.map (restrict (Mixed.apply D.coords z)) := rfl
  have hq (z) : Y.chain.val z q = Mixed.apply D.coords z j := by
    simp [Y, X, q, FrameChart.thenMap, FrameChart.pull, FrameChart.entries,
      Mixed.chart, Mixed.chain]
  have hd' (i) : (r i).totalDegree ≤ FrameChart.format b k := by simp [r]
  have hn' (i) : Polynomial.norm₁ (r i) ≤ FrameChart.format b k := by
    rw [show r i = MvPolynomial.C _ from rfl, Polynomial.norm₁_C]
    exact (coeff_norm D.coords H i j).trans
      (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (FrameChart.format_bounds _ _).1))
  have hc'' (z) (hz : z ∈ (domain D a).P (interval n M h f)) :
      (R.fiber.extend δ).contains (Y.map z) (Y.chain.val z q) := by
    rw [hy, hq]
    have he := (A.into L hf hz).2.2
    simpa [map, continuation, j] using he
  have hw (x) : (R.fiber.extend δ).weight x = x := by
    by_cases ha : R.annulus <;> simp [Radii.fiber, LN.Fiber.extend, LN.Fiber.weight, ha]
  have he (z) (hz : z ∈ (domain D a).P (interval n M h f)) (i : Next a n) :
      (domain D a).D i (fun t => Y.chain.val t q) z =
        onGraph (r i) Y.chain.val z * (R.fiber.extend δ).weight (Y.chain.val z q) := by
    simp only [hq, hw, r, onGraph, MvPolynomial.eval_C]
    exact Mixed.frame_eq D.coords H hz i j
  refine ⟨Y.snoc (R.fiber.extend δ) q r hd' hn' hc'' he, funext fun z => ?_⟩
  simp only [FrameChart.snoc, hy, hq, map, Function.comp_apply, continuation, j]

/-- Over the counting part of one refined prefix every lift
keeps the ordinary variables. -/
theorem charts {g : LN.Space (m + 1) → ℂ}
    (hg : LN.GraphBudget (C.snoc R.fiber) δ g f) (L : Limits a n M B f h)
    (A : Approximation R e (parameterized U) M δ h (LN.tolerance f)) :
    ∃ Ds : Labels n → Patch n (bound n M),
      (∀ i, Admissible U (Ds i) R f) ∧
      (∀ i, ∃ T : FrameChart (domain (Ds i) a) (interval n M h f)
        ((C.snoc R.fiber).extend δ).domain ((C.snoc R.fiber).extend δ).frame
        (Fintype.card (Next a n) + p) (size B f k), T.map = map U (Ds i)) ∧
      (∀ z ∈ (source a e).K 1, ∀ y, R.fiber.contains (U.map z) y →
        ∃ i, Fin.snoc (U.map z) y ∈ map U (Ds i) '' (domain (Ds i) a).K 1) ∧
      (∀ x : Index n → ℝ, ∀ u : Fin a → ℂ,
        let w := join u (positive x)
        restrict w ∈ (source a e).K 1 → R.fiber.contains (U.map (restrict w)) (w (.inr none)) →
          ∃ i v, join u (positive v) ∈ (domain (Ds i) a).K 1 ∧
            map U (Ds i) (join u (positive v)) = continuation U w) := by
  have hf : 0 < f := by have := LN.arity_le_graph_budget hg; omega
  obtain ⟨c, hc', hc⟩ := hg.cell_budget
  obtain ⟨Ds, hm, hi, hpos⟩ := A.charts (Int.natCast_nonneg M) hg.1 L.positive hg.slack.1 hg.slack.2.le
  have ha (i) : Admissible U (Ds i) R f := hm i
  refine ⟨Ds, ha, fun i => (ha i).chart L hf hc hc', ?_, ?_⟩
  · intro z hz y hy
    have hb := (mem_K _ _ z).mp hz
    let u : Param a h := ⟨ordinary z, fun i => (hb.1 i).trans_lt (Real.one_lt_exp_iff.mpr L.positive)⟩
    let w := tail (extend z y)
    have he : base w = tail z := rfl
    have hw : R.fiber.contains (parameterized U u (base w)) (w none) := by
      change R.fiber.contains (U.map (join (ordinary z) (tail z))) y
      rwa [join_eq]
    obtain ⟨i, v, hv, hi'⟩ := hi u w (he.symm ▸ hb.2) hw
    refine ⟨i, join (ordinary z) v, (mem_K _ _ _).mpr ⟨hb.1, hv⟩, ?_⟩
    have hj : join (ordinary z) w = extend z y := join_eq (extend z y)
    simp only [map, Function.comp_apply, Mixed.apply, tail_join, ordinary_join, hi', hj,
      continuation, restrict_extend]
    rfl
  · intro x u w hw hy
    rw [restrict_join] at hw hy
    have hb := (mem_K _ _ _).mp hw
    let u' : Param a h := ⟨u, fun i => (hb.1 i).trans_lt (Real.one_lt_exp_iff.mpr L.positive)⟩
    obtain ⟨i, v, hv, he⟩ := hpos u' x hb.2 hy
    refine ⟨i, v, (mem_K _ _ _).mpr ⟨hb.1, hv⟩, ?_⟩
    simp only [map, Mixed.apply, Function.comp_apply, tail_join, ordinary_join, he, w]

/-- The prefix differential and the identity in the last
coordinate act in independent blocks before substitution. -/
theorem continuation_derivative (z : Next a n → ℂ)
    (hz : restrict z ∈ (source a e).P (Real.exp h)) :
    ∃ L : (Next a n → ℂ) →L[ℂ] LN.Space (m + 1), HasFDerivAt (continuation U) L z ∧
      ∀ v, L v = Fin.snoc (fderiv ℂ U.map (restrict z) (restrict v)) (v (.inr none)) := by
  let P : (Next a n → ℂ) →L[ℂ] (Prior a n → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (includeBase i)
  let Q := (fderiv ℂ U.map (restrict z)).comp P
  let L : (Next a n → ℂ) →L[ℂ] LN.Space (m + 1) :=
    ContinuousLinearMap.pi (Fin.snoc (fun i => (ContinuousLinearMap.proj i).comp Q)
      (ContinuousLinearMap.proj (.inr none)))
  refine ⟨L, ?_, ?_⟩
  · apply hasFDerivAt_pi.mpr
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [continuation, Fin.snoc_last]
      exact (ContinuousLinearMap.proj (.inr none) : (Next a n → ℂ) →L[ℂ] ℂ).hasFDerivAt
    · simp only [continuation, Fin.snoc_castSucc]
      have hu := (U.diff hz).hasFDerivAt.comp z P.hasFDerivAt
      exact (ContinuousLinearMap.proj i : LN.Space m →L[ℂ] ℂ).hasFDerivAt.comp z hu
  · intro v
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;>
      simp only [L, ContinuousLinearMap.pi_apply, Fin.snoc_last, Fin.snoc_castSucc] <;> rfl

theorem continuation_regular (z : Next a n → ℂ) (hz : restrict z ∈ (source a e).P (Real.exp h))
    (hr : Function.Bijective (fderiv ℂ U.map (restrict z))) :
    DifferentiableAt ℂ (continuation U) z ∧ Function.Bijective (fderiv ℂ (continuation U) z) := by
  obtain ⟨L, hL, he⟩ := continuation_derivative (U := U) z hz
  rw [hL.fderiv]
  refine ⟨hL.differentiableAt, ?_, ?_⟩
  · intro x y h
    rw [he, he] at h
    have hb : restrict x = restrict y := hr.1 (by simpa using congrArg Fin.init h)
    have hv : x (.inr none) = y (.inr none) := by simpa using congrFun h (Fin.last m)
    rw [← extend_restrict x, hb, hv, extend_restrict]
  · intro y
    obtain ⟨v, hv⟩ := hr.2 (Fin.init y)
    refine ⟨extend v (y (Fin.last m)), ?_⟩
    rw [he, restrict_extend, hv]
    exact Fin.snoc_init_self y

/-- Invertible derivatives of the old chart remain invertible.
For this statement point coordinates are to be omitted. -/
theorem Admissible.regular (A : Admissible U D R f) (L : Limits a n M B f h) (hf : 0 < f)
    (hr : ∀ z ∈ (source a e).P (Real.exp h), Function.Bijective (fderiv ℂ U.map z))
    {z : Next a n → ℂ} (hz : z ∈ (domain D a).P (interval n M h f)) :
    Function.Bijective (fderiv ℂ (map U D) z) := by
  have hb := (A.into L hf hz).1
  obtain ⟨hd, hd'⟩ := continuation_regular _ hb (hr _ hb)
  have ht := ((mem_P _ _ z).mp hz).2
  have hn (i) := Product.nonzero ht (Finset.mem_univ i)
  obtain ⟨K, hK, _⟩ := Mixed.derivative D.coords hn
  rw [map, fderiv_comp z hd hK.differentiableAt]
  exact hd'.comp (Mixed.regular D.coords D.injective hn)

end

end SharpLN.Walls.Step
