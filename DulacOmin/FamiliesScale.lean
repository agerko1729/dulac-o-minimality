module

public import DulacOmin.FamiliesPolynomial
public import DulacOmin.FamiliesCone

@[expose] public section

/-!
# Removing the square and the coordinate choice

Every finite-time segment lies in some dilated unit square. The
compactness and norm estimate adapt
[`Hilbert16.rescale`](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Hilbert16/Rescale.lean)
from finite collections of cycles to individual segments. Two real
parameters record the scale and its reciprocal in the formula.
-/

noncomputable section
open Set Dulac Dulac.Surface Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
namespace DulacOmin

variable {A : Type} {d : ℕ} {T : Set Atom} {V : A × Plane → Plane} {H : Set (A × Plane)}
local notation "Lx" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "Ly" => ContinuousLinearMap.snd ℝ ℝ ℝ

def scaleDomain (H : Set (A × Plane)) : Set ((A × ℝ × ℝ) × Plane) :=
  {w | (w.1.1, w.1.2.1 • w.2) ∈ H ∧ w.2 ∈ Metric.ball 0 1}

theorem mono_scale_iff (a : A) (x y : Plane) :
    (a, x, y) ∈ Cone.mono V H Lx ↔ ∃ p : ℝ × ℝ, p.1 * p.2 = 1 ∧
      ((a, p), p.2 • x, p.2 • y) ∈ Cone.mono (scaleField V) (scaleDomain H) Lx := by
  constructor
  · rintro ⟨t, u, ht, h₀, h₁, hu⟩
    have hc : ContinuousOn u (Icc 0 t) := fun z hz => (hu z hz).1.continuousAt.continuousWithinAt
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : Plane)).mp
      (isCompact_Icc.image_of_continuousOn hc).isBounded
    have hb (z) (hz : z ∈ Icc 0 t) : ‖u z‖ < r := mem_ball_zero_iff.mp (hr ⟨z, hz, rfl⟩)
    have hr' : 0 < r := (norm_nonneg _).trans_lt (hb 0 (left_mem_Icc.mpr ht.le))
    refine ⟨(r, r⁻¹), mul_inv_cancel₀ hr'.ne', t, fun s => r⁻¹ • u s, ht,
      congrArg (r⁻¹ • ·) h₀, congrArg (r⁻¹ • ·) h₁, ?_⟩
    intro z hz
    change HasDerivAt _ (r⁻¹ • V (a, r • r⁻¹ • u z)) z ∧
      ((a, r • r⁻¹ • u z) ∈ H ∧ r⁻¹ • u z ∈ Metric.ball 0 1) ∧
      r⁻¹ * (V (a, r • r⁻¹ • u z)).1 ≠ 0
    rw [smul_inv_smul₀ hr'.ne']
    refine ⟨(hu z hz).1.const_smul r⁻¹, ⟨(hu z hz).2.1, ?_⟩,
      mul_ne_zero (inv_ne_zero hr'.ne') (hu z hz).2.2⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr'.le),
      inv_mul_lt_iff₀ hr', mul_one]
    exact hb z hz
  rintro ⟨⟨r, s⟩, hrs, t, u, ht, h₀, h₁, hu⟩
  have he (w : Plane) : r • s • w = w := by rw [smul_smul, hrs, one_smul]
  refine ⟨t, fun z => r • u z, ht, (congrArg (r • ·) h₀).trans (he x),
    (congrArg (r • ·) h₁).trans (he y), ?_⟩
  intro z hz
  obtain ⟨hd, ⟨hm, _⟩, hn⟩ := hu z hz
  change HasDerivAt u (s • V (a, r • u z)) z at hd
  change s * (V (a, r • u z)).1 ≠ 0 at hn
  exact ⟨(hd.const_smul r).congr_deriv (he _), hm, (mul_ne_zero_iff.mp hn).2⟩

def swapDomain (H : Set (A × Plane)) : Set (A × Plane) := {w | (w.1, w.2.swap) ∈ H}

theorem mono_swap_iff (a : A) (x y : Plane) :
    (a, x, y) ∈ Cone.mono V H Ly ↔
      (a, x.swap, y.swap) ∈ Cone.mono (swapField V) (swapDomain H) Lx := by
  let L := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  constructor
  · rintro ⟨t, u, ht, hx, hy, hu⟩
    exact ⟨t, L ∘ u, ht, congrArg L hx, congrArg L hy, fun s hs =>
      ⟨L.hasFDerivAt.comp_hasDerivAt s (hu s hs).1, (hu s hs).2⟩⟩
  rintro ⟨t, u, ht, hx, hy, hu⟩
  exact ⟨t, L ∘ u, ht, congrArg L hx, congrArg L hy, fun s hs =>
    ⟨L.hasFDerivAt.comp_hasDerivAt s (hu s hs).1, (hu s hs).2⟩⟩

def SquarePassage (T : Set Atom) : Prop :=
  ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {d : ℕ} {V : A × Plane → Plane} {H : Set (A × Plane)},
    PolynomialFamily d V → DefMap T univ V → Definable T H →
    H ⊆ {w | w.2 ∈ Metric.ball 0 1} → Definable T (Cone.mono V H Lx)

theorem unitSquare_definable : Definable T (Metric.ball (0 : Plane) 1) := by
  have h : Definable T (Ioo (-1 : ℝ) 1) :=
    ((DefMap.const (-1 : ℝ)).less DefMap.var).inter (DefMap.var.less (DefMap.const (1 : ℝ)))
  have he : Metric.ball (0 : Plane) 1 = Lx ⁻¹' Ioo (-1) 1 ∩ Ly ⁻¹' Ioo (-1) 1 := by
    ext w
    change w ∈ Metric.ball _ _ ↔ (-1 < w.1 ∧ w.1 < 1) ∧ (-1 < w.2 ∧ w.2 < 1)
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_lt, abs_lt]
  rw [he]
  exact (h.pull Lx).inter (h.pull Ly)

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem SquarePassage.monoX (h : SquarePassage T) (hp : PolynomialFamily d V)
    (hv : DefMap T univ V) (hk : Definable T H) : Definable T (Cone.mono V H Lx) := by
  let k := DefMap.var (T := T) (X := (A × ℝ × ℝ) × Plane)
  let p := k.fst.fst.pair (k.fst.snd.fst.smul k.snd)
  have hV : DefMap T univ (scaleField V) := k.fst.snd.snd.smul (p.map hv)
  have hK : Definable T (scaleDomain H) := (p.test hk).inter (k.snd.test unitSquare_definable)
  have hd := h hp.scale hV hK (fun _ hx => hx.2)
  let q := DefMap.var (T := T) (X := (A × Ends) × ℝ × ℝ)
  have hprod := ((q.snd.fst.smul q.snd.snd).sub (DefMap.const (1 : ℝ))).test .origin
  have hm := ((q.fst.fst.pair q.snd).pair
    ((q.snd.snd.smul q.fst.snd.fst).pair (q.snd.snd.smul q.fst.snd.snd))).test hd
  have he : Cone.mono V H Lx = {w : A × Ends | ∃ p : ℝ × ℝ, p.1 * p.2 - 1 = 0 ∧
      ((w.1, p), p.2 • w.2.1, p.2 • w.2.2) ∈ Cone.mono (scaleField V) (scaleDomain H) Lx} := by
    ext ⟨a, x, y⟩
    simpa only [mem_ofPred_eq, sub_eq_zero] using (mono_scale_iff (V := V) (H := H) a x y)
  rw [he]
  exact (hprod.inter hm).ex

theorem SquarePassage.monoY (h : SquarePassage T) (hp : PolynomialFamily d V)
    (hv : DefMap T univ V) (hk : Definable T H) : Definable T (Cone.mono V H Ly) := by
  let L := (Ly).prod Lx
  let k := DefMap.var (T := T) (X := A × Plane)
  let p := k.fst.pair (k.snd.apply L)
  have hV : DefMap T univ (swapField V) := (p.map hv).apply L
  have hK : Definable T (swapDomain H) := p.test hk
  have hd := h.monoX hp.swap hV hK
  let q := DefMap.var (T := T) (X := A × Ends)
  have he : Cone.mono V H Ly = {w : A × Ends |
      (w.1, w.2.1.swap, w.2.2.swap) ∈ Cone.mono (swapField V) (swapDomain H) Lx} :=
    Set.ext fun w => mono_swap_iff w.1 w.2.1 w.2.2
  rw [he]
  exact (q.fst.pair ((q.snd.fst.apply L).pair (q.snd.snd.apply L))).test hd

end DulacOmin
