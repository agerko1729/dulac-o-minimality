module

public import SharpLN.StripDepth
public import SharpLN.PuncturedProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Remaining curve estimates in the regular-zero induction

The single-strip estimate, including the last fractional strip, is
supplied by normalized charts. The transverse sample estimate comes
from the lower-dimensional slice. `CurveReduction` makes precise what
is still required of the holomorphic curve. It suffices to prove it
for positive inner radii. The outer and inner levels in the grouping
are exactly the ones in §4.2.
-/

namespace SharpLN.Annular

open SharpLN.AnnularRecursion SharpLN.Strips MeasureTheory Set

noncomputable section

set_option autoImplicit false

def outer (B : ℕ) : ℝ := 1 + 2 * margin B

theorem outer_gt {B : ℕ} (hB : 2 ≤ B) : Strip.R B < outer B := by
  unfold Strip.R outer
  linarith [margin_pos hB]

variable {ι : Type} {A : Product ι} {l : ℝ} {m B d : ℕ}

/-- Log width, which is absent from the parameter budget. -/
def width (A : Product ι) (i : ι) (B : ℕ) : ℝ :=
  Real.log (outer B) - Real.log (A.inner i / outer B)

theorem in_annular_region (hB : 2 ≤ B) {i : ι} (hi : i ∈ A.euler)
    {z : ι → ℂ} (hz : z ∈ A.K (Strip.R B)) :
    ‖z i‖ ∈ Ioc (A.inner i / outer B) (outer B) := by
  have ho := outer_gt hB
  have hp := (Strip.R_pos hB).trans ho
  obtain ⟨hne, hin⟩ := hz.2 i hi
  refine ⟨(div_lt_iff₀ hp).mpr ?_, (hz.1 i).trans ho.le⟩
  rw [mul_comm]
  exact hin.trans_lt (mul_lt_mul_of_pos_right ho (norm_pos_iff.mpr hne))

variable [Fintype ι] [DecidableEq ι]

/-- Slice estimate for every test tuple of the given degree, allowing
constant perturbations and any choice and ordering of rows. -/
def SliceBound (G : Chain A l m B) (d : ℕ) (q : ℝ) : Prop :=
  ∀ (T : Tests ι m d) (i : ι) (w : ℂ) (pick : Rest i → ι) (S : Finset (ι → ℂ)),
    (∀ x ∈ S, x ∈ A.K (1 + 6 * margin B) ∧ x i = w ∧
      (∀ j, G.system T x (pick j) = 0) ∧ Transverse (G.system T) i pick x) →
    (S.card : ℝ) ≤ q

theorem Chain.slice_bound (G : Chain A l m B) {q : ℝ} (hq : 0 ≤ q)
    (hchild : ∀ k ≤ A.euler.card, k ≤ Fintype.card ι - 1 →
      AtMost RegularCounts (Fintype.card ι - 1) k (growth B) d q) : SliceBound G d q :=
  fun T i w pick S hz => G.transverse_bound T i w
    (by linarith [margin_pos G.format_ge]) le_rfl pick S hz hq hchild

/-- Data to be produced by perturbation, the area and energy formulas,
coarea, and the argument principle with the cut phase bound. The
perturbed test system may depend on the original finite sample. -/
inductive CurveSample (G : Chain A l m B) (i : ι) (d : ℕ) (N q w : ℝ) : Prop where
  | mk {k : ℕ} {X : Type} [MeasurableSpace X] (x : Fin k → X) (z : Fin k → ι → ℂ)
      (T : Tests ι m d) (μ : Measure X) [IsFiniteMeasure μ] (σ g : X → ℝ)
      (ℓ : ℝ → ℝ) (good : ℝ → Prop)
      (hN : N ≤ k) (hinj : Function.Injective z) (hz : ∀ j, G.RegularOn T (Strip.R B) (z j))
      (hm : Measurable σ) (hσ : ∀ y, 0 < σ y) (hx : ∀ j, σ (x j) = ‖z j i‖)
      (harea : μ.real (σ ⁻¹' Ioc (A.inner i / outer B) (outer B)) ≤
        (Fintype.card ι + A.euler.card : ℕ) * Real.pi * (1 + 6 * margin B) ^ 2 * q)
      (henergy : ∀ j : ℕ, j < ⌊width A i B⌋₊ → unitMass μ (depth (outer B) σ) j ≤ threshold B q →
        CutEnergy μ (depth (outer B) σ) g ℓ good q j)
      (hpair : ∀ u v : ℝ, 0 < u → u + 1 < v → v < width A i B → good u → good v →
        ℓ u ≤ 2 * Real.sqrt (2 * Real.pi * q * threshold B q) →
        ℓ v ≤ 2 * Real.sqrt (2 * Real.pi * q * threshold B q) →
        μ.real (depth (outer B) σ ⁻¹' Ioo u v) ≤ 2 * threshold B q →
        (sampleMeasure x).real (depth (outer B) σ ⁻¹' Ioo u v) ≤
          2 * ((100 / Strip.β B) ^ (2 * Fintype.card ι) * w))

theorem CurveSample.cutSample {G : Chain A l m B} {i : ι} (hi : i ∈ A.euler)
    (hp : 0 < A.inner i) {N q w : ℝ} (hq : 1 ≤ q) (hw : 1 ≤ w)
    (hchild : AtMost RegularCounts (Fintype.card ι) (A.euler.card - 1) (growth B) d w)
    (h : CurveSample G i d N q w) :
    CutSample (Fintype.card ι) A.euler.card B N q w := by
  have ho : 1 < outer B := (Strip.R_ge G.format_ge).trans_lt (outer_gt G.format_ge)
  have hR := zero_lt_one.trans ho
  have hr : 0 < A.inner i / outer B := div_pos hp hR
  have hrR : A.inner i / outer B ≤ outer B :=
    ((div_le_one hR).mpr ((A.le_one i hi).trans ho.le)).trans ho.le
  have hL : 0 ≤ width A i B := sub_nonneg.mpr ((Real.log_le_log_iff hr hR).mpr hrR)
  have hb := margin_pos G.format_ge
  have he : 0 < threshold B q := by unfold threshold; positivity
  cases h with
  | @mk k X inst x z T μ fin σ g ℓ good hN hinj hz hm hσ hx harea henergy hpair =>
    refine .mk x μ σ hN hr hrR hm hσ ?_ harea ?_
    · intro j
      rw [hx j]
      exact in_annular_region G.format_ge hi (hz j).1
    · exact G.sample_cut_bounds T i hi hR le_rfl x z hinj hz σ hm hx
        (zero_le_one.trans hw) hchild he (zero_lt_one.trans_le hq) hL henergy hpair

/-- This is a hypothesis. It requires the curve data from the
slice bound and the child bound for the phase systems. -/
def CurveReduction : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (P : Product J) (L : ℝ) (k b t : ℕ)
    (G : Chain P L k b) (T : Tests J k t) (F : Finset (J → ℂ)) (i : J) (q w : ℝ),
    (∀ j ∈ P.euler, 0 < P.inner j) → i ∈ P.euler →
    (∀ z ∈ F, G.IsRegularZero T z) → 1 ≤ q → 1 ≤ w → SliceBound G t q →
    AtMost RegularCounts (2 * Fintype.card J - 1) (P.euler.card - 1) (growth b) (2 * t) w →
    CurveSample G i t F.card q w

theorem cutReduction_of_curve (hc : CurveReduction) : CutReduction RegularCounts := by
  intro n s b t N q w hs _ _ _ hN hq hw hslice hstrip hphase
  cases hN with
  | @mk J inst dec P L k b t G T F hz =>
    obtain ⟨P', G', he, hp, _, hreg⟩ := G.positive_radius_sample T F (fun x hx => (hz x hx).1)
    rw [← he] at hs hslice hstrip hphase ⊢
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hs
    have hsamp := hc J P' L k b t G' T F i q w hp hi (fun z h => (hreg z h).2.2.mpr (hz z h))
      hq hw (G'.slice_bound (zero_le_one.trans hq) hslice) hphase
    apply hsamp.cutSample hi (hp _ hi) hq hw
    intro b' t' N' hb' hn' hbound ht' hN'
    exact hstrip b' t' N' hb' hn' hbound (by omega) hN'

/-- Conditional modulus-uniform bound for the regular zeros. It
requires the ordinary estimate and the curve reduction, but neither
the strip estimate nor the transverse slice estimate as input. -/
theorem regular_zeros_of_curve {E₀ : ℕ → ℕ} (hE : Primrec E₀)
    (h₀ : ∀ n B d N, RegularCounts n 0 B d N → N ≤ ((d : ℝ) + 2) ^ E₀ B)
    (hc : CurveReduction) :
    ∃ E : ℕ → ℕ, Primrec E ∧
      ∀ (J : Type) [Fintype J] [DecidableEq J] (P : Product J) (L : ℝ) (k b t : ℕ)
        (G : Chain P L k b) (T : Tests J k t),
        {z | G.IsRegularZero T z}.Finite ∧
        {z | G.IsRegularZero T z}.ncard ≤ (t + 2) ^ E b :=
  regular_zeros_of_cuts hE h₀ (cutReduction_of_curve hc)

end

end SharpLN.Annular
