module

public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial degree bounds in the annular descent

Section 4.5 of `papers/sharp-ln/paper.tex`. We bound a relation of
attainable counts. This lets inner radii, test coefficients and finite
samples vary independently on every recursive call. The quantitative
theorem below is conditional on an ordinary estimate and a geometric
one-step reduction. The numerical induction knows no annular modulus.
-/

set_option autoImplicit false

namespace SharpLN.AnnularRecursion

/-- The dimension and the number of Euler derivatives are separate. -/
def height (n s : ℕ) : ℕ := (n + 1) * 2 ^ s

theorem height_pos (n s : ℕ) : 0 < height n s := by
  unfold height
  positivity

theorem height_mono {n n' s s' : ℕ} (hn : n ≤ n') (hs : s ≤ s') :
    height n s ≤ height n' s' :=
  Nat.mul_le_mul (Nat.succ_le_succ hn) (Nat.pow_le_pow_right (by decide) hs)

theorem slice_lt {n s k : ℕ} (hn : 0 < n) (hk : k ≤ s) :
    height (n - 1) k < height n s := by
  refine lt_of_le_of_lt (height_mono le_rfl hk) ?_
  exact mul_lt_mul_of_pos_right (by omega : n - 1 + 1 < n + 1) (by positivity)

/-- Phase cuts can almost double the dimension but lose one Euler derivative. -/
theorem phase_height {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    height (2 * n - 1) (s - 1) = n * 2 ^ s := by
  unfold height
  have hpow : 2 ^ s = 2 ^ (s - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hs]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * n), hpow]
  ring

theorem phase_lt {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    height (2 * n - 1) (s - 1) < height n s := by
  rw [phase_height hn hs, height]
  exact mul_lt_mul_of_pos_right (by omega) (by positivity)

theorem strip_lt {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    height n (s - 1) < height n s :=
  lt_of_le_of_lt (height_mono (by omega) le_rfl) (phase_lt hn hs)

/-- Format and packing allowance per recursive call. -/
def growth (B : ℕ) : ℕ := (10 ^ 8 * B) ^ (8 * B)

/-- After `k` applications of the one-step format bound. -/
def allowance (B k : ℕ) : ℕ := growth^[k] B

/-- Two additional steps cover constants and ordinary rescaling. -/
def ceiling (B : ℕ) : ℕ := allowance B (height B B + 2)

/-- Largest ordinary exponent through the given format, inclusive. -/
def runningMax (E₀ : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (E₀ 0) (fun n x => max (E₀ (n + 1)) x)

/-- Update of the degree exponent for one level of the counting argument. -/
def update (H e : ℕ) : ℕ := 7 * e + 9 + 2 * H

/-- The format ceiling is held fixed while the exponent is iterated. -/
def level (E₀ : ℕ → ℕ) (B i : ℕ) : ℕ :=
  (update (ceiling B))^[i] (runningMax E₀ (ceiling B) + 1)

/-- Exponent for any starting dimension and Euler count bounded by `B`. -/
def exponent (E₀ : ℕ → ℕ) (B : ℕ) : ℕ := level E₀ B (height B B)

private theorem pow_primrec : Primrec₂ (fun x y : ℕ => x ^ y) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem growth_primrec : Primrec growth :=
  pow_primrec.comp (Primrec.nat_mul.comp (.const _) .id) (Primrec.nat_mul.comp (.const _) .id)

theorem depth_primrec : Primrec (fun B => height B B) :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp .id (.const _))
    (pow_primrec.comp (.const _) .id)

theorem ceiling_primrec : Primrec ceiling :=
  Primrec.nat_iterate (Primrec.nat_add.comp depth_primrec (.const _)) .id
    (growth_primrec.comp₂ .right)

theorem runningMax_primrec {E₀ : ℕ → ℕ} (h : Primrec E₀) : Primrec (runningMax E₀) :=
  Primrec.nat_rec₁ (E₀ 0)
    (Primrec.nat_max.comp₂ ((h.comp Primrec.succ).comp₂ .left) .right)

theorem update_primrec : Primrec₂ update :=
  (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .snd) (.const _))
    (Primrec.nat_mul.comp (.const _) .fst)).to₂

theorem exponent_primrec {E₀ : ℕ → ℕ} (h : Primrec E₀) : Primrec (exponent E₀) :=
  Primrec.nat_iterate depth_primrec
    (Primrec.succ.comp ((runningMax_primrec h).comp ceiling_primrec))
    (update_primrec.comp₂ (ceiling_primrec.comp₂ .left) .right)

theorem growth_mono : Monotone growth := by
  intro B K h
  unfold growth
  by_cases hk : K = 0
  · have : B = 0 := by omega
    rw [this, hk]
  · exact le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _)
      (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left _ h))

theorem le_growth (B : ℕ) : B ≤ growth B := by
  by_cases hb : B = 0
  · simp [hb]
  · unfold growth
    calc
      B ≤ (10 ^ 8 * B) ^ 1 := by simp; omega
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)

theorem allowance_succ (B k : ℕ) : allowance B (k+1) = growth (allowance B k) :=
  Function.iterate_succ_apply' _ k B

theorem allowance_mono (B : ℕ) : Monotone (allowance B) :=
  monotone_nat_of_le_succ (fun k => by rw [allowance_succ]; exact le_growth _)

theorem le_ceiling (B : ℕ) : B ≤ ceiling B :=
  allowance_mono B (Nat.zero_le _)

theorem le_runningMax (E₀ : ℕ → ℕ) {b K : ℕ} (hb : b ≤ K) : E₀ b ≤ runningMax E₀ K := by
  induction K with
  | zero => have : b = 0 := by omega
            subst b
            rfl
  | succ k ih =>
    change E₀ b ≤ max (E₀ (k+1)) (runningMax E₀ k)
    by_cases he : b = k + 1
    · subst b
      exact le_max_left _ _
    · exact le_trans (ih (by omega)) (le_max_right _ _)

theorem level_succ (E₀ : ℕ → ℕ) (B i : ℕ) :
    level E₀ B (i+1) = update (ceiling B) (level E₀ B i) :=
  Function.iterate_succ_apply' _ i _

theorem level_mono (E₀ : ℕ → ℕ) (B : ℕ) : Monotone (level E₀ B) :=
  monotone_nat_of_le_succ (fun k => by rw [level_succ, update]; omega)

/-- Increasing the format never lowers this exponent. No monotonicity
of the ordinary exponent is needed. -/
theorem exponent_mono (E₀ : ℕ → ℕ) : Monotone (exponent E₀) := by
  intro B B' hB
  have hd := height_mono hB hB
  have ha (k : ℕ) : allowance B k ≤ allowance B' k := by
    induction k with
    | zero => exact hB
    | succ k ih => rw [allowance_succ, allowance_succ]; exact growth_mono ih
  have hc : ceiling B ≤ ceiling B' :=
    (ha _).trans (allowance_mono B' (Nat.add_le_add_right hd 2))
  have hm : Monotone (runningMax E₀) :=
    monotone_nat_of_le_succ fun _ => le_max_right _ _
  have hl (i : ℕ) : level E₀ B i ≤ level E₀ B' i := by
    induction i with
    | zero => exact Nat.succ_le_succ (hm hc)
    | succ i ih =>
      rw [level_succ, level_succ]
      unfold update
      omega
  exact (hl _).trans (level_mono E₀ B' hd)

/-- Absorb the grouped-strip and cut bounds of §4.5. Only the number
`M` of exceptional strips or groups enters, never the total length. -/
theorem absorb {H e : ℕ} {x M W V : ℝ} (hx : 2 ≤ x) (hH : 1 ≤ H)
    (hM : 0 ≤ M) (hm : M ≤ H * (1 + x ^ e) ^ 5)
    (hw : W ≤ H * x ^ (2 * e)) (hv : V ≤ H * x ^ (2 * e)) :
    (5 * M + 3) * W + (4 * M + 2) * V ≤ x ^ update H e := by
  have hx1 : 1 ≤ x := by linarith
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hm' : M ≤ 32 * H * x ^ (5 * e) := by
    calc
      M ≤ H * (1 + x ^ e) ^ 5 := hm
      _ ≤ H * (2 * x ^ e) ^ 5 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        have he : 1 ≤ x ^ e := one_le_pow₀ hx1
        linarith
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm e 5]; ring
  have h1 : 1 ≤ (H : ℝ) * x ^ (5 * e) :=
    one_le_mul_of_one_le_of_one_le hH1 (one_le_pow₀ hx1)
  have hc : 9 * M + 5 ≤ 293 * H * x ^ (5 * e) := by
    linarith only [hm', h1]
  have h293 : (293 : ℝ) ≤ x ^ 9 := by
    calc
      (293 : ℝ) ≤ 2 ^ (9 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hx _
  have hpow : (H : ℝ) ≤ x ^ H := by
    calc
      (H : ℝ) ≤ (2 : ℝ) ^ H := by
        exact_mod_cast (Nat.lt_two_pow_self (n := H)).le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hx _
  calc
    (5 * M + 3) * W + (4 * M + 2) * V
        ≤ (5 * M + 3) * (H * x ^ (2 * e)) + (4 * M + 2) * (H * x ^ (2 * e)) :=
      add_le_add (mul_le_mul_of_nonneg_left hw (by positivity))
        (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = (9 * M + 5) * (H * x ^ (2 * e)) := by ring
    _ ≤ (293 * H * x ^ (5 * e)) * (H * x ^ (2 * e)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (293 * (H : ℝ) ^ 2) * x ^ (7 * e) := by
      rw [show 7 * e = 5 * e + 2 * e by omega, pow_add]
      ring
    _ ≤ (x ^ 9 * (x ^ H) ^ 2) * x ^ (7 * e) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul h293 (pow_le_pow_left₀ (by positivity) hpow _) (by positivity)
        (by positivity)
    _ = x ^ update H e := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      unfold update
      omega

/-- `C n s B d N` means that `N` is an attainable count. One may use
sums of local multiplicities over finite samples. -/
abbrev Counts := ℕ → ℕ → ℕ → ℕ → ℝ → Prop

/-- All counts at these dimensions with valid format and degree below
the caps. No monotonicity of the relation itself is required. -/
def AtMost (C : Counts) (n s B d : ℕ) (q : ℝ) : Prop :=
  ∀ b t N, 2 ≤ b → n ≤ b → b ≤ B → t ≤ d → C n s b t N → N ≤ q

/-- Inputs to the numerical induction. `q` covers slices, `w` covers
strip and cut charts. Before applying the recursion one must derive
the decomposition of each count from the geometry. -/
structure Estimates (C : Counts) (E₀ : ℕ → ℕ) : Prop where
  /-- The ordinary problem may use any rescaled format up to `growth B`. -/
  ordinary : ∀ n B d N, n ≤ B → 2 ≤ B → C n 0 B d N →
    ∃ b ≤ growth B, N ≤ ((d : ℝ) + 2) ^ E₀ b
  /-- The three calls in §§4.1–4.4. In particular the phase call
  shares radial coordinates between reflected copies. -/
  descend : ∀ n s B d N q w, 0 < s → s ≤ n → n ≤ B → 2 ≤ B → C n s B d N →
    1 ≤ q → 1 ≤ w →
    (∀ k ≤ s, k ≤ n - 1 → AtMost C (n - 1) k (growth B) d q) →
    AtMost C n (s - 1) (growth B) (2 * d) w →
    AtMost C (2 * n - 1) (s - 1) (growth B) (2 * d) w →
    ∃ M W V : ℝ, 0 ≤ M ∧ M ≤ growth B * (1 + q) ^ 5 ∧
      W ≤ growth B * w ∧ V ≤ growth B * w ∧
      N ≤ (5 * M + 3) * W + (4 * M + 2) * V

/-- A node with height at most `i` after `k` steps of format growth.
The invariant `k + i ≤ height B B` allows a larger format at each
child while keeping the primitive-recursive iteration length fixed. -/
theorem bound_level {C : Counts} {E₀ : ℕ → ℕ} (h : Estimates C E₀) (B i : ℕ) :
    ∀ k n s b d N, k + i ≤ height B B → height n s ≤ i → s ≤ n → n ≤ b → 2 ≤ b →
      b ≤ allowance B k → C n s b d N → N ≤ ((d : ℝ) + 2) ^ level E₀ B i := by
  induction i with
  | zero =>
    intro k n s b d N hki hns
    have := height_pos n s
    omega
  | succ i ih =>
    intro k n s b d N hki hns hsn hnb hb hb' hcount
    have hk : growth b ≤ allowance B (k + 1) := by
      rw [allowance_succ]
      exact growth_mono hb'
    have hU : growth b ≤ ceiling B :=
      hk.trans (allowance_mono B (by omega : k + 1 ≤ height B B + 2))
    have hx : 2 ≤ (d : ℝ) + 2 := by exact_mod_cast (by omega : 2 ≤ d + 2)
    have hx1 : 1 ≤ (d : ℝ) + 2 := le_trans (by norm_num) hx
    by_cases hs : s = 0
    · subst s
      obtain ⟨b', hb'', hz⟩ := h.ordinary _ _ _ _ hnb hb hcount
      refine hz.trans (pow_le_pow_right₀ hx1 ?_)
      calc
        E₀ b' ≤ runningMax E₀ (ceiling B) := le_runningMax E₀ (hb''.trans hU)
        _ ≤ level E₀ B 0 := Nat.le_add_right _ _
        _ ≤ _ := level_mono E₀ B (Nat.zero_le _)
    have hs' : 0 < s := by omega
    have hn : 0 < n := by omega
    let x := (d : ℝ) + 2
    let e := level E₀ B i
    have child (m j D : ℕ) (hmj : j ≤ m) (hlt : height m j < height n s) :
        AtMost C m j (growth b) D (((D : ℝ) + 2) ^ e) := by
      intro b' d' N' hb₂ hmb hbU hd' hz
      have h₁ := ih (k + 1) m j b' d' N' (by omega) (by omega) hmj hmb hb₂ (hbU.trans hk) hz
      refine h₁.trans (pow_le_pow_left₀ (by positivity) ?_ e)
      exact_mod_cast (Nat.add_le_add_right hd' 2)
    have hcut (m j : ℕ) (hmj : j ≤ m) (hlt : height m j < height n s) :
        AtMost C m j (growth b) (2 * d) (x ^ (2 * e)) := by
      intro b' d' N' hb₂ hmb hbU hd' hz
      refine (child m j (2 * d) hmj hlt b' d' N' hb₂ hmb hbU hd' hz).trans ?_
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ e
      simp only [Nat.cast_mul, Nat.cast_ofNat, x]
      nlinarith only [hx, sq_nonneg (d : ℝ)]
    obtain ⟨M, W, V, hM, hm, hw, hv, hN⟩ :=
      h.descend n s b d N (x ^ e) (x ^ (2 * e)) hs' hsn hnb hb hcount
        (one_le_pow₀ hx1) (one_le_pow₀ hx1)
        (fun j hj hj' => child _ _ _ hj' (slice_lt hn hj))
        (hcut _ _ (by omega) (strip_lt hn hs'))
        (hcut _ _ (by omega) (phase_lt hn hs'))
    have hU' : (growth b : ℝ) ≤ ceiling B := by exact_mod_cast hU
    have hH : 1 ≤ ceiling B := by have := le_growth b; omega
    rw [level_succ]
    refine hN.trans (absorb hx hH hM ?_ ?_ ?_)
    · exact hm.trans (mul_le_mul_of_nonneg_right hU' (by positivity))
    · exact hw.trans (mul_le_mul_of_nonneg_right hU' (by positivity))
    · exact hv.trans (mul_le_mul_of_nonneg_right hU' (by positivity))

/-- Aggregate the three reductions with the explicit exponent of §4.5. -/
theorem bound {C : Counts} {E₀ : ℕ → ℕ} (h : Estimates C E₀)
    {n s B d : ℕ} {N : ℝ} (hs : s ≤ n) (hn : n ≤ B) (hB : 2 ≤ B) (hN : C n s B d N) :
    N ≤ ((d : ℝ) + 2) ^ exponent E₀ B :=
  bound_level h B (height B B) 0 n s B d N (by simp) (height_mono hn (hs.trans hn))
    hs hn hB le_rfl hN

/-- All problems satisfying the displayed reductions for a *common*
ordinary exponent share a single primitive-recursive degree exponent. -/
theorem uniform_bound {E₀ : ℕ → ℕ} (h : Primrec E₀) :
    ∃ E : ℕ → ℕ, Primrec E ∧ ∀ C : Counts, Estimates C E₀ →
      ∀ n s B d N, s ≤ n → n ≤ B → 2 ≤ B → C n s B d N → N ≤ ((d : ℝ) + 2) ^ E B :=
  ⟨exponent E₀, exponent_primrec h, fun _ hC _ _ _ _ _ => bound hC⟩

end SharpLN.AnnularRecursion
