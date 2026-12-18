module

public import SharpLN.CoreScaling
public import SharpLN.EndBuffers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Refining a centered disc or annulus

Each elementary map is affine and nondegenerate. The counting
images cover the original axis and the buffered images lie
in the axis of the given larger size.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Refinement

noncomputable section

open Set Walls Deep

abbrev Axis := Option Edge

def count (e : Axis) : Set ℂ :=
  {z | ‖z‖ ≤ 1 ∧ ∀ E, e = some E → z ≠ 0 ∧ E.inner ≤ ‖z‖}

def buffer (e : Axis) (R : ℝ) : Set ℂ :=
  {z | ‖z‖ < R ∧ ∀ E, e = some E → E.inner < R * ‖z‖}

theorem buffer_ne {E : Edge} {z : ℂ} {R : ℝ} (h : z ∈ buffer (some E) R) : z ≠ 0 := by
  intro he
  have hi := h.2 E rfl
  rw [he, norm_zero, mul_zero] at hi
  exact hi.not_ge E.inner_bounds.1

def weight (e : Axis) (z : ℂ) : ℂ := if e.isSome then z else 1

/-- The type records that each center lies on its original
counting axis and every retained core has positive length. -/
inductive Map (D : ℝ) : Axis → Type where
  | ordinary (c : ℂ) (hc : ‖c‖ ≤ 1) : Map D none
  | endDisc (E : Edge) (c : ℂ) (hc : c ∈ count (some E)) : Map D (some E)
  | core (E : Edge) (h : long E D) : Map D (some E)

variable {D : ℝ} {e : Axis}

namespace Map

def source : Map D e → Axis
  | .ordinary _ _ => none
  | .endDisc _ _ _ => none
  | .core E h => some (shrink E D h)

def apply (T : Map D e) (β : ℝ) (v : ℂ) : ℂ :=
  match T with
  | .ordinary c _ => c + (β : ℂ) * v
  | .endDisc _ c _ => EndChart.map c β v
  | .core _ _ => factor D * v

def multiplier (T : Map D e) (β : ℝ) (v : ℂ) : ℂ :=
  match T with
  | .ordinary _ _ => β
  | .endDisc _ _ _ => EndChart.multiplier β v
  | .core _ _ => 1

def pole : Map D e → Bool
  | .endDisc _ _ _ => true
  | _ => false

def slope (T : Map D e) (β : ℝ) : ℂ :=
  match T with
  | .ordinary _ _ => β
  | .endDisc _ c _ => c * β
  | .core _ _ => factor D

def region (T : Map D e) (β : ℝ) : Set ℂ :=
  match T with
  | .ordinary c _ => Metric.ball c (2 * β)
  | .endDisc _ c _ => Metric.ball c (2 * β * ‖c‖)
  | .core E _ => {z | z ≠ 0 ∧ D ≤ DeepLog.depth E (-Real.log ‖z‖)}

variable (T : Map D e) {β R h γ : ℝ}

theorem derivative (v : ℂ) : HasDerivAt (T.apply β) (T.slope β) v := by
  cases T with
  | ordinary c _ => exact (hasDerivAt_const_mul (β : ℂ)).const_add c
  | endDisc _ c _ => exact (EndChart.factor_deriv β v).const_mul c
  | core _ _ => exact hasDerivAt_const_mul _

theorem slope_ne (hb : 0 < β) : T.slope β ≠ 0 := by
  have hn : (β : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  cases T with
  | ordinary => exact hn
  | endDisc _ _ hc => exact mul_ne_zero (hc.2 _ rfl).1 hn
  | core => exact factor_ne _

theorem frame (hb : 0 ≤ β) (hb' : β ≤ 1 / 4) {v : ℂ} (hv : ‖v‖ < 2) :
    ‖T.multiplier β v‖ ≤ 1 ∧
      weight T.source v * T.slope β = T.multiplier β v * weight e (T.apply β v) ∧
      HasDerivAt (T.multiplier β) (if T.pole then -(T.multiplier β v) ^ 2 else 0) v := by
  cases T with
  | ordinary c hc =>
    refine ⟨?_, by simp [source, multiplier, slope, weight], hasDerivAt_const _ _⟩
    change ‖(β : ℂ)‖ ≤ 1
    rw [Complex.norm_of_nonneg hb]; linarith
  | endDisc E c hc =>
    obtain ⟨hn, hd, hd'⟩ := EndChart.data (c := c) hb hb' hv
    refine ⟨hn.trans (by linarith), ?_, hd'⟩
    have he := ((EndChart.factor_deriv β v).const_mul c).unique hd
    simpa [weight, source, apply, slope, multiplier] using he
  | core E he =>
    exact ⟨norm_one.le, by simp [weight, source, apply, slope, multiplier, mul_comm], hasDerivAt_const _ _⟩

theorem image (hb : 0 < β) (hh : h ≤ 1) (hh' : Real.exp h ≤ 2)
    {v : ℂ} (hv : v ∈ buffer T.source (Real.exp h)) : T.apply β v ∈ T.region β := by
  have hp := hv.1.trans_le hh'
  cases T with
  | ordinary c hc =>
    rw [apply, region, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_of_nonneg hb.le, mul_comm]
    exact mul_lt_mul_of_pos_right hp hb
  | endDisc E c hc =>
    rw [apply, region, Metric.mem_ball, dist_eq_norm, EndChart.map, EndChart.factor,
      mul_add, mul_one, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_of_nonneg hb.le,
      mul_comm ‖c‖, mul_comm β]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hp hb) (norm_pos_iff.mpr (hc.2 E rfl).1)
  | core E hE =>
    have hn := buffer_ne hv
    exact ⟨mul_ne_zero (factor_ne _) hn, (factor_buffer hE hh hn hv.1 (hv.2 _ rfl)).le⟩

theorem within (hd : 0 < D) (hb : 0 ≤ β) (hR : 1 + 2 * β < R) (hl : 1 < R * (1 - 2 * β)) :
    T.region β ⊆ buffer e R := by
  have hr : 1 < R := by linarith
  intro z hz
  cases T with
  | ordinary c hc =>
    have h₁ := dist_triangle z c 0
    simp only [dist_zero_right] at h₁
    have h₂ : dist z c < 2 * β := hz
    exact ⟨by linarith, by simp⟩
  | endDisc E c hc =>
    have h₁ := dist_triangle z c 0
    have h₂ := dist_triangle c z 0
    simp only [dist_zero_right] at h₁ h₂
    rw [dist_comm c z] at h₂
    have hv : dist z c < 2 * β * ‖c‖ := hz
    have ha : (1 - 2 * β) * ‖c‖ < ‖z‖ := by linarith
    refine ⟨by linarith [hc.1, mul_le_mul_of_nonneg_left hc.1 hb], ?_⟩
    intro E' he
    have ht := mul_lt_mul_of_pos_left ha (show 0 < R by linarith)
    have ht' := mul_le_mul_of_nonneg_right hl.le (norm_nonneg c)
    exact (hc.2 E' he).2.trans_lt (by linarith)
  | core E hE =>
    have hp : 0 < DeepLog.depth E (-Real.log ‖z‖) := hd.trans_le hz.2
    have hx : -Real.log ‖z‖ ∈ E.range := by
      cases E with
      | ray => exact hp.le
      | segment L ht =>
        change 0 < min _ _ at hp
        exact ⟨(lt_min_iff.mp hp).1.le, (sub_pos.mp (lt_min_iff.mp hp).2).le⟩
    obtain ⟨ha, hu⟩ := (E.log_closed hz.1).mp hx
    refine ⟨ha.trans_lt hr, ?_⟩
    intro E' he
    cases Option.some.inj he
    exact hu.trans_lt (lt_mul_of_one_lt_left (norm_pos_iff.mpr hz.1) hr)

theorem deep {i : Edge} (h : T.source = some i) :
    ∃ E, e = some E ∧ (∀ w ∈ T.region β, D ≤ DeepLog.depth E (-Real.log ‖w‖)) ∧
      ∀ v, T.apply β v = factor D * v := by
  cases T with
  | ordinary => simp [source] at h
  | endDisc => simp [source] at h
  | core E hl => exact ⟨E, rfl, fun _ hw => hw.2, fun _ => rfl⟩

theorem small {ι : Type*} [DecidableEq ι] (A : Product ι) (i : ι)
    (hi : i ∈ A.euler ↔ e.isSome) (he : T.source = none)
    (hb : 0 ≤ β) (hg : 8 * β ≤ γ) (hg' : γ ≤ 1) : Small A i (T.region β) γ := by
  have h (c : ℂ) : Small A i (Metric.ball c (2 * β * ‖if i ∈ A.euler then c else 1‖)) γ := by
    have ht := Small.ball (A := A) (i := i) c (show 0 ≤ 8 * β by positivity) (hg.trans hg')
    rw [show 8 * β * ‖if i ∈ A.euler then c else 1‖ / 4 =
      2 * β * ‖if i ∈ A.euler then c else 1‖ by ring] at ht
    exact ⟨ht.1, fun x hx y hy z hz => (ht.2 _ hx _ hy _ hz).trans
      (mul_le_mul_of_nonneg_right hg (norm_nonneg _))⟩
  cases T with
  | ordinary c hc =>
    have hn : i ∉ A.euler := by simpa using hi
    simpa [region, hn] using h c
  | endDisc E c hc =>
    have hn : i ∈ A.euler := by simpa using hi
    simpa [region, hn] using h c
  | core => simp [source] at he

end Map

end

end SharpLN.Annular.Refinement
