module

public import SharpLN.LogApproximation
public import SharpLN.AnnularGrid
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Relative meshes on the ends of an annulus

Centers are chosen inside the actual end. The cost depends
on the width in log modulus but never on the location of the
end. The same result applies to positive real subintervals.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Deep

noncomputable section

open Set Complex DeepLog AnnularRecursion

variable {ι : Type*} [DecidableEq ι] {A : Product ι} {γ : ℝ}

/-- Radius of a small polar patch scales with the absolute
value of its center. -/
theorem Small.ball {i : ι} (c : ℂ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    Small A i (Metric.ball c (γ * ‖if i ∈ A.euler then c else 1‖ / 4)) γ := by
  let r := γ * ‖if i ∈ A.euler then c else 1‖ / 4
  constructor
  · intro x hx y hy t ht
    have hv := convex_ball c r hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have he : (1 - t) • x + t • y = line x (y - x) t := by
      simp only [line, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rwa [he] at hv
  · intro x hx y hy w hw
    have hd : ‖y - x‖ ≤ 2 * r := by
      have h₁ := Metric.mem_ball.mp hx
      have h₂ := Metric.mem_ball.mp hy
      have h₃ := dist_triangle y c x
      rw [dist_comm c x, dist_eq_norm y x] at h₃
      unfold r
      linarith
    by_cases hi : i ∈ A.euler
    · simp only [r, ite_eq_left hi] at hd
      simp only [ite_eq_left hi] at hw ⊢
      have h₁ := Metric.mem_ball.mp hw
      have h₂ := dist_triangle c w 0
      rw [dist_comm c w, dist_zero_right, dist_zero_right] at h₂
      have h₃ := mul_le_mul_of_nonneg_right hg' (norm_nonneg c)
      have h₄ : ‖c‖ / 2 ≤ ‖w‖ := by linarith [norm_nonneg c]
      linarith [mul_le_mul_of_nonneg_left h₄ hg]
    · simp only [r, ite_eq_right hi, norm_one, mul_one] at hd ⊢
      linarith

def netSize (L B : ℕ) := (2 * (L + 4) * (4000 * B) + 1) ^ 2

theorem netSize_primrec : Primrec₂ netSize :=
  ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp
    (Primrec.succ.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const _) (Primrec.nat_add.comp .fst (.const _)))
      (Primrec.nat_mul.comp (.const _) .snd))) (.const _)).to₂

/-- Relative coverage, including for an arbitrarily small
inner end of the form `a ≤ |z| ≤ a exp L`. -/
theorem end_net {L B : ℕ} (hB : 2 ≤ B) (U : Set ℂ) (b : ℝ) (hn : ∀ z ∈ U, z ≠ 0)
    (hU : ∀ z ∈ U, |Real.log ‖z‖ - b| ≤ L) :
    ∃ S : Finset U, S.card ≤ netSize L B ∧
      ∀ z : U, ∃ c ∈ S, ‖z.val / c.val - 1‖ < margin B / 10 := by
  let f := fun (z : U) (i : Bool) =>
    if i then (Complex.log z.val).re - b else (Complex.log z.val).im
  have hf (z : U) (i : Bool) : |f z i| ≤ (L + 4 : ℕ) := by
    cases i
    · change |(Complex.log z.val).im| ≤ (L + 4 : ℕ)
      push_cast
      rw [abs_le]
      have hl := Nat.cast_nonneg (α := ℝ) L
      exact ⟨by linarith [neg_pi_lt_log_im z.val, Real.pi_lt_four],
        by linarith [log_im_le_pi z.val, Real.pi_lt_four]⟩
    · change |(Complex.log z.val).re - b| ≤ (L + 4 : ℕ)
      rw [log_re]
      exact (hU _ z.property).trans (Nat.cast_le.mpr (by omega))
  obtain ⟨S, hS, hs⟩ := AnnularCharts.grid_cover hB f hf
  refine ⟨S, by simpa only [netSize, Fintype.card_bool] using hS, ?_⟩
  intro z
  obtain ⟨c, hc, he⟩ := hs z
  refine ⟨c, hc, ?_⟩
  let t := Complex.log z.val - Complex.log c.val
  have h₁ : |t.re| < margin B / 40 := by
    simpa only [f, ↓reduceIte, sub_sub_sub_cancel_right, t, sub_re] using he true
  have h₂ : |t.im| < margin B / 40 := he false
  have ht : ‖t‖ < margin B / 20 :=
    (norm_le_abs_re_add_abs_im t).trans_lt (by linarith)
  have hsmall : margin B ≤ 1 := by
    unfold margin
    have hb : (2 : ℝ) ≤ B := Nat.cast_le.mpr hB
    apply (div_le_one (by positivity)).mpr
    linarith
  have hu : Complex.exp t = z.val / c.val := by
    rw [show t = Complex.log z.val - Complex.log c.val from rfl, Complex.exp_sub,
      Complex.exp_log (hn _ z.property), Complex.exp_log (hn _ c.property)]
  rw [← hu]
  exact (norm_exp_sub_one_le (show ‖t‖ ≤ 1 by linarith)).trans_lt (by linarith)

def lower (e : Walls.Edge) : ℝ :=
  match e with
  | .ray => 0
  | .segment T _ => -T

theorem split (e : Walls.Edge) {t L : ℝ} (ht : -t ∈ e.range) :
    L ≤ depth e (-t) ∨ |t| ≤ L ∨ |t - lower e| ≤ L := by
  have h : t ≤ 0 := neg_nonneg.mp (e.nonneg ht)
  by_cases ho : |t| ≤ L
  · exact .inr (.inl ho)
  have he : L ≤ -t := by rw [abs_of_nonpos h] at ho; linarith
  cases e with
  | ray => exact .inl he
  | segment T hp =>
    by_cases hi : L ≤ T - -t
    · exact .inl (le_min he hi)
    right; right
    change |t - -T| ≤ L
    have hu : -t ≤ T := ht.2
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- All remaining points are deep inside the annulus. Choose
`U` as the full counting annulus or just its positive axis. -/
theorem core_or_discs (e : Walls.Edge) {L B : ℕ} (hB : 2 ≤ B) (U : Set ℂ)
    (hU : ∀ z ∈ U, z ≠ 0 ∧ -Real.log ‖z‖ ∈ e.range) :
    ∃ S : Finset ℂ, (↑S : Set ℂ) ⊆ U ∧ S.card ≤ 2 * netSize L B ∧ ∀ z ∈ U,
      L ≤ depth e (-Real.log ‖z‖) ∨ ∃ c ∈ S, ‖z / c - 1‖ < margin B / 10 := by
  classical
  let part := fun b => {z ∈ U | |Real.log ‖z‖ - b| ≤ L}
  have hc (b : ℝ) : ∃ S : Finset ℂ, (↑S : Set ℂ) ⊆ U ∧ S.card ≤ netSize L B ∧
      ∀ z ∈ part b, ∃ c ∈ S, ‖z / c - 1‖ < margin B / 10 := by
    obtain ⟨T, hT, hcov⟩ := end_net hB (part b) b (fun z hz => (hU z hz.1).1) (fun _ hz => hz.2)
    refine ⟨T.image Subtype.val, ?_, Finset.card_image_le.trans hT, ?_⟩
    · intro z hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      exact x.property.1
    · intro z hz
      obtain ⟨x, hx, he⟩ := hcov ⟨z, hz⟩
      exact ⟨x.val, Finset.mem_image_of_mem _ hx, he⟩
  obtain ⟨S, hS, hs, h₁⟩ := hc 0
  obtain ⟨T, hT, ht, h₂⟩ := hc (lower e)
  refine ⟨S ∪ T, by simpa using union_subset hS hT, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  intro z hz
  rcases split e (L := L) (hU _ hz).2 with hd | hu | hl
  · exact .inl hd
  · obtain ⟨c, hc, he⟩ := h₁ z ⟨hz, by simpa using hu⟩
    exact .inr ⟨c, Finset.mem_union_left _ hc, he⟩
  · obtain ⟨c, hc, he⟩ := h₂ z ⟨hz, hl⟩
    exact .inr ⟨c, Finset.mem_union_right _ hc, he⟩

end

end SharpLN.Annular.Deep
