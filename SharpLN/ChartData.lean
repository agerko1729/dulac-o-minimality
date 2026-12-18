module

public import SharpLN.DomainMargins
public import SharpLN.RadiusCharts
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Polynomial tests of the original domain on normalized charts

A prefix projection retains every chain entry of the chart.
Hence its pullback of a radius also contains the corresponding
fiber coordinate. Squaring these two outputs compares the
original radii without charging a reciprocal small radius.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN.Charts

noncomputable section

open Annular MvPolynomial

variable {n a t c k f p : ℕ} {δ l : ℝ} {C : Cell n}
  {A : Product (Fin a)} {F : Fiber n}

abbrev On (A : Product (Fin a)) (l : ℝ) (C : Cell n) (δ : ℝ) (p k : ℕ) :=
  FrameChart A l (C.extend δ).domain (C.extend δ).frame p k

def forget (U : On A l (C.snoc F) δ p k) : On A l C δ p k where
  chain := U.chain
  map z := Fin.init (U.map z)
  coord j := U.coord j.castSucc
  entry _ _ := U.entry _ _
  into _ hz := (U.into hz).1
  multiplier i j := U.multiplier i j.castSucc
  degree_le _ _ := U.degree_le _ _
  norm_le _ _ := U.norm_le _ _
  frame_eq z hz i j := by
    have := U.frame_eq z hz i j.castSucc
    simp only [Cell.extend, Cell.frame, Fin.snoc_castSucc] at this
    exact this

def widened {B : ℕ} (G : Annular.Chain A l p k) (h : k ≤ B) : Annular.Chain A l p B where
  format_ge := G.format_ge.trans h
  dim_le := G.dim_le.trans h
  length_le := G.length_le.trans h
  enlarged := G.enlarged
  gap_le := G.gap_le.trans (Nat.cast_le.mpr h)
  val := G.val
  rule := G.rule
  holomorphic := G.holomorphic
  bounded := fun z hz i => (G.bounded z hz i).trans (Nat.cast_le.mpr h)
  degree_le := fun i j => (G.degree_le i j).trans h
  norm_le := fun i j => (G.norm_le i j).trans (Nat.cast_le.mpr h)
  ode := G.ode

def Presented (A : Product (Fin a)) (l : ℝ) (B : ℕ) (v : Space a → ℂ) :=
  ∃ (m : ℕ) (G : Annular.Chain A l m B) (Q : Poly (Fin a) m),
    Q.totalDegree ≤ 2*B ∧ ∀ z ∈ A.P l, v z = onGraph Q G.val z

variable (U : On A l C δ p k)

include U in
theorem presented_const (b : ℂ) : Presented A l (FrameChart.format k f) (fun _ => b) := by
  have hk : k ≤ FrameChart.format k f := (Nat.le_add_right _ _).trans (FrameChart.format_bounds _ _).1
  exact ⟨p, widened U.chain hk, MvPolynomial.C b, by simp, by simp [onGraph]⟩

theorem presented_coord (j : Fin n) : Presented A l (FrameChart.format k f) (fun z => U.map z j) := by
  have hk : k ≤ FrameChart.format k f := (Nat.le_add_right _ _).trans (FrameChart.format_bounds _ _).1
  have hp := U.chain.format_ge
  exact ⟨p, widened U.chain hk, X (.inr (U.coord j)), by simp; omega,
    fun _ _ => by simp [onGraph, widened, U.entry]⟩

variable (hp : 0 < δ) (hl : δ < 1) (hg : 1 / (1 - δ) ≤ (f : ℝ))

include hp hl hg in
theorem presented_test (q : Fin p) {v : Space n → ℂ} (s b : ℂ)
    (hv : FunctionBudget (C.extend δ) c v t) (ht : t ≤ f) :
    Presented A l (FrameChart.format k f)
      (fun z => b * ((s * v (U.map z))^2 - (U.chain.val z q)^2)) := by
  obtain ⟨m, G, P, hG, hd, _, he⟩ := hv.extended_presentation ht hp hl hg
  let H := U.pull (fromOriginal G hG)
  let Q := FrameChart.subst U.right (statePoly (n := n) P)
  let R : Poly (Fin a) (p + m) := MvPolynomial.C s * Q
  let Y : Poly (Fin a) (p + m) := X (.inr (Fin.castAdd m q))
  have hR : R.totalDegree ≤ f := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (FrameChart.degree_subst_le _ _).trans ((statePoly_degree _).trans hd)
  have hk := (FrameChart.format_bounds k f).1
  have hk' := U.chain.format_ge
  refine ⟨p + m, H, MvPolynomial.C b * (R^2 - Y^2), ?_, fun z hz => ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_pow _ _).trans (by omega)
    · exact (totalDegree_pow _ _).trans (by simp [Y]; omega)
  · have hx : onGraph Q H.val z = v (U.map z) := by
      rw [show onGraph Q H.val z = onGraph (statePoly (n := n) P) (fromOriginal G hG).val (U.map z)
        from U.pull_output _ _ _, he _ (U.into hz)]
      exact statePoly_eval _ _ _
    have hy : onGraph Y H.val z = U.chain.val z q := by
      simp [Y, H, onGraph, FrameChart.pull, FrameChart.entries]
    unfold onGraph at hx hy ⊢
    simp only [R, map_mul, map_sub, map_pow, eval_C, hx, hy]

include hp hl hg in
theorem presented_outer (T : On A l (C.snoc F) δ p k) (x : Space n → ℂ)
    (hx : FunctionBudget (C.extend δ) c (fun z => x z / (δ : ℂ)) t) (ht : t ≤ f) :
    Presented A l (FrameChart.format k f)
      (fun z => (x (Fin.init (T.map z)))^2 - (T.map z (Fin.last n))^2) := by
  have h := presented_test (forget T) hp hl hg (T.coord (Fin.last n)) (δ : ℂ) 1 hx ht
  have he : (δ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simpa only [forget, one_mul, mul_div_cancel₀ _ he, T.entry] using h

include hp hl hg in
theorem presented_inner (T : On A l (C.snoc F) δ p k) (x : Space n → ℂ)
    (hx : FunctionBudget (C.extend δ) c (fun z => (δ : ℂ) * x z) t) (ht : t ≤ f) :
    Presented A l (FrameChart.format k f)
      (fun z => (T.map z (Fin.last n))^2 - (x (Fin.init (T.map z)))^2) := by
  have h := presented_test (forget T) hp hl hg (T.coord (Fin.last n)) (δ : ℂ)⁻¹ (-1) hx ht
  have he : (δ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simpa only [forget, ← mul_assoc, inv_mul_cancel₀ he, one_mul, neg_one_mul, neg_sub, T.entry] using h

include hp hl hg in
theorem presented_check (hc : (C.extend δ).budget t) (ht : t ≤ f) (i : Fin n) (b : Bool) :
    Presented A l (FrameChart.format k f) (fun z => C.check (U.map z) i b) := by
  induction C generalizing t with
  | nil => exact i.elim0
  | @snoc n C F ih =>
    obtain ⟨_, c, u, ht', hF, hs⟩ := hc
    have hu : u ≤ f := by omega
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Cell.check, Fin.snoc_last]
      cases F with
      | point => exact presented_const U _
      | disc a =>
        cases b with
        | false => exact presented_const U _
        | true => exact presented_outer hp hl hg U (fun _ => a) hF hu
      | punctured x =>
        cases b with
        | false => exact presented_const U _
        | true => exact presented_outer hp hl hg U x hF hu
      | annulus x y =>
        obtain ⟨u, v, hx, hy, hcost⟩ := hF
        cases b with
        | false => exact presented_inner hp hl hg U x hx (by omega)
        | true => exact presented_outer hp hl hg U y hy (by omega)
    · simp only [Cell.check, Fin.snoc_castSucc]
      exact ih (forget U) ht' (by omega) j

end

end SharpLN.LN.Charts
