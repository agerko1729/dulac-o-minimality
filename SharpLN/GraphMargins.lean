module

public import SharpLN.LogNoetherian
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Positive margins in real LN cells

Keep a positive lower bound on every strict inequality in the
fibers. The lower bound may tend to zero near the boundary.
Point coordinates stay zero. All radii are evaluated on the
original domain; their continuity there follows from the budget
on the extension, even if the ambient representatives are not
continuous outside that domain.
-/

namespace SharpLN.LN

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n c k : ℕ} {C : Cell n} {δ : ℝ} {f : Space n → ℂ}

theorem FunctionBudget.continuousOn (h : FunctionBudget C c f k) : ContinuousOn f C.domain := by
  by_cases hn : n = 0
  · subst n
    have he : f = fun _ => f 0 := funext fun x => congrArg f (Subsingleton.elim x 0)
    rw [he]
    exact continuousOn_const
  rw [FunctionBudget, ite_eq_right hn] at h
  obtain ⟨N, G, p, he, _⟩ := h
  have hh : ContinuousOn G.value C.domain := continuousOn_pi.mpr
    (fun i x hx => (G.analytic x hx i).continuousAt.continuousWithinAt)
  exact (p.continuous_eval.comp_continuousOn hh).congr he

private theorem real_continuous (hd : 0 < δ) (hd' : δ ≤ 1)
    (hf : FunctionBudget (C.extend δ) c f k) :
    ContinuousOn (fun x => f (liftReal x)) C.realDomain := by
  have hh : Continuous (liftReal (n := n)) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  exact hf.continuousOn.comp hh.continuousOn
    (fun _ hx => (C.domain_subset_extend hd hd') (real_mem_domain C hx))

theorem GraphBudget.continuousOn (h : GraphBudget C δ f k) :
    ContinuousOn (fun x => f (liftReal x)) C.realDomain := by
  obtain ⟨hd, hd', _, _, _, c, t, _, hf, _⟩ := h
  exact real_continuous hd hd'.le hf

def Fiber.pointCondition (F : Fiber n) (t : ℝ) : Prop :=
  match F with
  | .point => t = 0
  | _ => True

def Fiber.gap (F : Fiber n) (x : RealSpace n) (t : ℝ) : ℝ :=
  match F with
  | .point => 1
  | .disc r => ‖r‖ - |t|
  | .punctured r => min t (‖r (liftReal x)‖ - t)
  | .annulus l r => min (t - ‖l (liftReal x)‖) (‖r (liftReal x)‖ - t)

theorem Fiber.gap_pos (F : Fiber n) (x : RealSpace n) (t : ℝ) :
    F.pointCondition t ∧ 0 < F.gap x t ↔ F.contains (liftReal x) t ∧ F.positive t := by
  cases F with
  | point => simp [pointCondition, gap, contains, positive]
  | disc r => simp [pointCondition, gap, contains, positive, Real.norm_eq_abs]
  | punctured r =>
    simp only [pointCondition, gap, contains, positive, lt_min_iff, sub_pos, true_and,
      Complex.norm_real, Real.norm_eq_abs]
    constructor
    · rintro ⟨ht, hu⟩
      exact ⟨⟨by exact_mod_cast ht.ne', by rwa [abs_of_pos ht]⟩, ht⟩
    · rintro ⟨⟨_, hu⟩, ht⟩
      rw [abs_of_pos ht] at hu
      exact ⟨ht, hu⟩
  | annulus l r =>
    simp only [pointCondition, gap, contains, positive, lt_min_iff, sub_pos, true_and,
      Complex.norm_real, Real.norm_eq_abs]
    constructor
    · rintro ⟨hl, hu⟩
      have ht := (norm_nonneg _).trans_lt hl
      rw [abs_of_pos ht]
      exact ⟨⟨hl, hu⟩, ht⟩
    · rintro ⟨h, ht⟩
      rwa [abs_of_pos ht] at h

/-- All fiber inequalities hold with a common lower margin. -/
def Cell.inside : {n : ℕ} → Cell n → RealSpace n → ℝ → Prop
  | _, .nil, _, _ => True
  | _, .snoc B F, x, t =>
      B.inside (Fin.init x) t ∧ F.pointCondition (x (Fin.last _)) ∧
      t ≤ F.gap (Fin.init x) (x (Fin.last _))

theorem Cell.inside_mono (C : Cell n) {x : RealSpace n} {s t : ℝ}
    (h : C.inside x t) (hs : s ≤ t) : C.inside x s := by
  induction C with
  | nil => trivial
  | snoc B F ih => exact ⟨ih h.1, h.2.1, hs.trans h.2.2⟩

theorem Cell.mem_iff_inside (C : Cell n) (x : RealSpace n) :
    x ∈ C.realDomain ↔ ∃ t > 0, C.inside x t := by
  induction C with
  | nil => exact ⟨fun _ => ⟨1, zero_lt_one, True.intro⟩, fun _ => mem_univ _⟩
  | snoc B F ih =>
    constructor
    · rintro ⟨hx, hf⟩
      obtain ⟨t, ht, hx'⟩ := (ih _).mp hx
      obtain ⟨hp, hg⟩ := (F.gap_pos _ _).mpr hf
      exact ⟨_, lt_min ht hg, B.inside_mono hx' (min_le_left _ _), hp, min_le_right _ _⟩
    · rintro ⟨t, ht, hx, hp, hg⟩
      exact ⟨(ih _).mpr ⟨t, ht, hx⟩, (F.gap_pos _ _).mp ⟨hp, ht.trans_le hg⟩⟩

private theorem real_outer (hd : 0 < δ) (hd' : δ ≤ 1)
    (hf : FunctionBudget (C.extend δ) c (fun z => f z / (δ : ℂ)) k) :
    ContinuousOn (fun x => f (liftReal x)) C.realDomain := by
  have hg := (real_continuous hd hd' hf).mul_const (δ : ℂ)
  simpa only [div_mul_cancel₀ _ (show (δ : ℂ) ≠ 0 by exact_mod_cast hd.ne')] using hg

private theorem real_inner (hd : 0 < δ) (hd' : δ ≤ 1)
    (hf : FunctionBudget (C.extend δ) c (fun z => (δ : ℂ) * f z) k) :
    ContinuousOn (fun x => f (liftReal x)) C.realDomain := by
  have hg := (real_continuous hd hd' hf).div_const (δ : ℂ)
  simpa only [mul_div_cancel_left₀ _ (show (δ : ℂ) ≠ 0 by exact_mod_cast hd.ne')] using hg

private theorem continuous_init : Continuous (Fin.init : RealSpace (n+1) → RealSpace n) :=
  continuous_pi fun j => continuous_apply j.castSucc

private theorem gap_limit (F : Fiber n) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hb : (F.extend δ).budget (C.extend δ) c k) {z : ℕ → RealSpace n} {x : RealSpace n}
    (hz : Tendsto z atTop (𝓝[C.realDomain] x)) (hx : x ∈ C.realDomain)
    {u : ℕ → ℝ} {a : ℝ} (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun i => F.gap (z i) (u i)) atTop (𝓝 (F.gap x a)) := by
  cases F with
  | point => exact tendsto_const_nhds
  | disc r => exact tendsto_const_nhds.sub hu.abs
  | punctured r =>
    have hr := ((real_outer hd hd' hb) x hx).tendsto.comp hz
    exact hu.min (hr.norm.sub hu)
  | annulus l r =>
    obtain ⟨i, j, hl, hr, _⟩ := hb
    have hl' := ((real_inner hd hd' hl) x hx).tendsto.comp hz
    have hr' := ((real_outer hd hd' hr) x hx).tendsto.comp hz
    exact (hu.sub hl'.norm).min (hr'.norm.sub hu)

theorem Cell.inside_limit (C : Cell n) (hd : 0 < δ) (hd' : δ ≤ 1) (hb : (C.extend δ).budget k)
    {z : ℕ → RealSpace n} {x : RealSpace n} (hz : Tendsto z atTop (𝓝 x))
    {r : ℕ → ℝ} {t : ℝ} (hr : Tendsto r atTop (𝓝 t)) (ht : 0 < t)
    (hp : ∀ i, 0 < r i) (h : ∀ i, C.inside (z i) (r i)) : C.inside x t := by
  induction C generalizing k with
  | nil => trivial
  | @snoc n B F ih =>
    obtain ⟨_, c, m, hc, hF, _⟩ := hb
    have h₁ := (continuous_init.tendsto x).comp hz
    have h₂ := ((continuous_apply (Fin.last n)).tendsto x).comp hz
    have hin : B.inside (Fin.init x) t := ih hc h₁ (fun i => (h i).1)
    have hx := (B.mem_iff_inside _).mpr ⟨t, ht, hin⟩
    have he : Tendsto (fun i => Fin.init (z i)) atTop (𝓝[B.realDomain] (Fin.init x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨h₁, Eventually.of_forall fun i =>
        (B.mem_iff_inside _).mpr ⟨_, hp i, (h i).1⟩⟩
    have hg := gap_limit F hd hd' hF he hx h₂
    have hpt : IsClosed {u | F.pointCondition u} := by
      cases F <;> simp [Fiber.pointCondition]
    exact ⟨hin, hpt.mem_of_tendsto h₂ (Eventually.of_forall fun i => (h i).2.1),
      le_of_tendsto_of_tendsto hr hg (Eventually.of_forall fun i => (h i).2.2)⟩

/-- Introduce one free positive coordinate, bounded above by
the margins of the chosen real cell. -/
def marginGraph (C : Cell n) (f : Space n → ℂ) : Set (RealSpace (n+1+1)) :=
  {y | 0 < y (Fin.last _) ∧ C.inside (Fin.init (Fin.init y)) (y (Fin.last _)) ∧
    f (liftReal (Fin.init (Fin.init y))) = (Fin.init y (Fin.last n) : ℂ)}

theorem margin_project (C : Cell n) (f : Space n → ℂ) : Fin.init '' marginGraph C f = graph C f := by
  ext x
  constructor
  · rintro ⟨y, ⟨ht, hi, hf⟩, rfl⟩
    exact ⟨(C.mem_iff_inside _).mpr ⟨_, ht, hi⟩, hf⟩
  · rintro ⟨hx, hf⟩
    obtain ⟨t, ht, hi⟩ := (C.mem_iff_inside _).mp hx
    refine ⟨Fin.snoc x t, ?_, Fin.init_snoc _ _⟩
    simp only [marginGraph, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
    exact ⟨ht, hi, hf⟩

/-- Relative closedness of the lifted graph on the open half-space.
No regularity of arbitrary representatives at cell edges is used. -/
theorem GraphBudget.margin_closed (h : GraphBudget C δ f k) :
    marginGraph C f = {y | 0 < y (Fin.last _)} ∩ closure (marginGraph C f) := by
  refine Subset.antisymm (fun _ hy => ⟨hy.1, subset_closure hy⟩) ?_
  rintro y ⟨hy, hcl⟩
  obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.mp hcl
  have hr := ((continuous_apply (Fin.last (n+1))).tendsto y).comp ht
  have h₁ := (continuous_init.tendsto y).comp ht
  have h₂ := (continuous_init.tendsto (Fin.init y)).comp h₁
  have hg := h.continuousOn
  obtain ⟨hd, hd', _, _, _, c, b, hC, _⟩ := h
  have hi := C.inside_limit hd hd'.le hC h₂ hr hy (fun i => (hz i).1) (fun i => (hz i).2.1)
  refine ⟨hy, hi, ?_⟩
  have hx := (C.mem_iff_inside _).mpr ⟨_, hy, hi⟩
  have he : Tendsto (fun i => Fin.init (Fin.init (z i))) atTop
      (𝓝[C.realDomain] (Fin.init (Fin.init y))) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₂, Eventually.of_forall fun i =>
      (C.mem_iff_inside _).mpr ⟨_, (hz i).1, (hz i).2.1⟩⟩
  have hf := (hg _ hx).tendsto.comp he
  have hv := ((Complex.continuous_ofReal.comp (continuous_apply (Fin.last n))).tendsto (Fin.init y)).comp h₁
  exact tendsto_nhds_unique ((tendsto_congr' (Eventually.of_forall fun i => (hz i).2.2)).mp hf) hv

end

end SharpLN.LN
