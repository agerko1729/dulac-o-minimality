module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A finite set of common directions for Lemma 2.1

We use signed displacements along basis vectors instead of the moment curve.
For dimension `k` and `h` forbidden subspaces there are at most `(2k)^h`
candidate directions. The clearance is `1 / (8 * (4(k+1))^h)`.
Both numbers are independent of the degree and of the subspaces.
-/

namespace SharpLN.FlagDirections

open scoped BigOperators InnerProductSpace

set_option autoImplicit false

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k : ℕ}

/-- Radius remaining after `h` adjustments, before normalizing the vector. -/
def radius (k h : ℕ) : ℝ := 1 / (4 * (4 * (k + 1 : ℝ))^h)

theorem radius_pos (k h : ℕ) : 0 < radius k h := by
  unfold radius
  positivity

theorem radius_succ (k h : ℕ) :
    radius k (h+1) = radius k h / (4 * (k + 1 : ℝ)) := by
  simp only [radius, pow_succ, div_div, mul_assoc]

theorem radius_half (k h : ℕ) : radius k (h+1) ≤ radius k h / 2 := by
  rw [radius_succ]
  apply div_le_div_of_nonneg_left (radius_pos _ _).le (by norm_num)
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  linarith

/-- A unit normal has a basis coefficient of absolute value at least `1/(k+1)`. -/
theorem large_coordinate (b : OrthonormalBasis (Fin k) ℝ E) (u : E) (hu : ‖u‖ = 1) :
    ∃ i, 1 / (k+1 : ℝ) ≤ |⟪b i, u⟫_ℝ| := by
  by_contra! h
  have hh : ‖u‖ ≤ (k : ℝ) / (k + 1) := by
    calc
      ‖u‖ = ‖∑ i, ⟪b i, u⟫_ℝ • b i‖ := by rw [b.sum_repr']
      _ ≤ ∑ i, ‖⟪b i, u⟫_ℝ • b i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin k, 1 / (k+1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [norm_smul, Real.norm_eq_abs, b.norm_eq_one, mul_one] using (h i).le
      _ = (k : ℝ) / (k+1) := by simp [div_eq_mul_inv]
  rw [hu, le_div_iff₀ (by positivity : (0 : ℝ) < k+1)] at hh
  linarith

/-- Sign and coordinate at one step. -/
def shift (b : OrthonormalBasis (Fin k) ℝ E) (h : ℕ) (p : Fin k × Bool) : E :=
  (radius k h / 2) • (if p.2 then b p.1 else -b p.1)

theorem norm_shift (b : OrthonormalBasis (Fin k) ℝ E) (h : ℕ) (p : Fin k × Bool) :
    ‖shift b h p‖ = radius k h / 2 := by
  have hh : 0 < radius k h / 2 := half_pos (radius_pos _ _)
  unfold shift
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  split <;> simp [b.norm_eq_one]

/-- The last adjustment is stored first, so that induction removes it by `Fin.tail`. -/
def trial (b : OrthonormalBasis (Fin k) ℝ E) (e : E) :
    (h : ℕ) → (Fin h → Fin k × Bool) → E
  | 0, _ => e
  | h+1, q => trial b e h (Fin.tail q) + shift b h (q 0)

/-- All candidates, including unsuccessful ones, remain near the prescribed pole. -/
theorem trial_near (b : OrthonormalBasis (Fin k) ℝ E) (e : E) (h : ℕ)
    (q : Fin h → Fin k × Bool) : ‖trial b e h q - e‖ + radius k h ≤ 1/4 := by
  induction h with
  | zero => simp [trial, radius]
  | succ h ih =>
    rw [trial]
    let v := trial b e h (Fin.tail q)
    let x := shift b h (q 0)
    change ‖v + x - e‖ + radius k (h+1) ≤ 1/4
    rw [add_sub_right_comm]
    have hv : ‖v - e‖ + radius k h ≤ 1/4 := ih (Fin.tail q)
    have hx : ‖x‖ = radius k h / 2 := norm_shift _ _ _
    linarith only [hv, hx, norm_add_le (v - e) x, radius_half k h]

private theorem either_sign (A B : ℝ) : |B| ≤ |A+B| ∨ |B| ≤ |A-B| := by
  have h := abs_sub (A+B) (A-B)
  rw [show (A+B)-(A-B)=2*B by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  by_contra! bad
  linarith only [bad.1, bad.2, h]

/-- The new normal can be separated by a suitable signed coordinate step. -/
theorem shift_new (b : OrthonormalBasis (Fin k) ℝ E) (h : ℕ) (v u : E)
    (hu : ‖u‖ = 1) :
    ∃ p, radius k (h+1) ≤ |⟪v + shift b h p, u⟫_ℝ| := by
  obtain ⟨i, hi⟩ := large_coordinate b u hu
  have hr : 0 < radius k h / 2 := half_pos (radius_pos _ _)
  have hd : 0 < (k : ℝ)+1 := by positivity
  have hb : radius k (h+1) ≤ |(radius k h / 2) * ⟪b i, u⟫_ℝ| := by
    rw [abs_mul, abs_of_pos hr, radius_succ]
    calc
      radius k h / (4 * (k+1 : ℝ)) ≤ radius k h / (2 * (k+1 : ℝ)) :=
        div_le_div_of_nonneg_left (radius_pos k h).le (by positivity) (by linarith)
      _ = (radius k h / 2) * (1 / (k+1 : ℝ)) := by rw [mul_one_div, div_div]
      _ ≤ _ := mul_le_mul_of_nonneg_left hi hr.le
  rcases either_sign ⟪v, u⟫_ℝ ((radius k h / 2) * ⟪b i, u⟫_ℝ) with hp|hm
  · refine ⟨(i, true), ?_⟩
    simpa [shift, inner_add_left, real_inner_smul_left] using hb.trans hp
  · refine ⟨(i, false), ?_⟩
    simpa [shift, inner_add_left, real_inner_smul_left, sub_eq_add_neg] using hb.trans hm

/-- Every shift preserves enough of each previous separation. -/
theorem shift_old (b : OrthonormalBasis (Fin k) ℝ E) (h : ℕ) (v u : E)
    (hu : ‖u‖ = 1) (hold : radius k h ≤ |⟪v, u⟫_ℝ|) (p : Fin k × Bool) :
    radius k (h+1) ≤ |⟪v + shift b h p, u⟫_ℝ| := by
  have hi := abs_real_inner_le_norm (shift b h p) u
  rw [norm_shift, hu, mul_one] at hi
  have ha := abs_sub ⟪v + shift b h p, u⟫_ℝ ⟪shift b h p, u⟫_ℝ
  rw [← inner_sub_left, add_sub_cancel_right] at ha
  linarith only [ha, hi, hold, radius_half k h]

theorem trial_separates (b : OrthonormalBasis (Fin k) ℝ E) (e : E)
    (h : ℕ) (u : Fin h → E) (hu : ∀ j, ‖u j‖ = 1) :
    ∃ q, ∀ j, radius k h ≤ |⟪trial b e h q, u j⟫_ℝ| := by
  induction h with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0⟩
  | succ h ih =>
    obtain ⟨q, hq⟩ := ih (Fin.tail u) (fun j => hu j.succ)
    obtain ⟨p, hp⟩ := shift_new b h (trial b e h q) (u 0) (hu 0)
    refine ⟨Fin.cons p q, ?_⟩
    simp only [trial, Fin.tail_cons, Fin.cons_zero]
    exact Fin.cases hp (fun j => shift_old b h (trial b e h q) _ (hu j.succ) (hq j) p)

/-- Normalize a trial to a unit vector. -/
def direction (b : OrthonormalBasis (Fin k) ℝ E) (e : E)
    (h : ℕ) (q : Fin h → Fin k × Bool) : E :=
  let v := trial b e h q
  ‖v‖⁻¹ • v

private theorem norm_unit (x : E) (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem trial_size (b : OrthonormalBasis (Fin k) ℝ E) (e : E) (he : ‖e‖ = 1)
    (h : ℕ) (q : Fin h → Fin k × Bool) :
    0 < ‖trial b e h q‖ ∧ ‖trial b e h q‖ ≤ 5/4 ∧ 3/4 ≤ ⟪trial b e h q, e⟫_ℝ := by
  let v := trial b e h q
  have hh : ‖v-e‖ + radius k h ≤ 1/4 := trial_near b e h q
  have hd : ‖v-e‖ ≤ 1/4 := by linarith only [hh, radius_pos k h]
  have ha := abs_norm_sub_norm_le v e
  rw [he, abs_le] at ha
  have hi := abs_real_inner_le_norm (v-e) e
  rw [inner_sub_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one, abs_le] at hi
  change 0 < ‖v‖ ∧ ‖v‖ ≤ 5/4 ∧ 3/4 ≤ ⟪v, e⟫_ℝ
  exact ⟨by linarith only [hd, ha.1], by linarith only [hd, ha.2], by linarith only [hd, hi.1]⟩

theorem direction_unit_positive (b : OrthonormalBasis (Fin k) ℝ E) (e : E)
    (he : ‖e‖ = 1) (h : ℕ) (q : Fin h → Fin k × Bool) :
    ‖direction b e h q‖ = 1 ∧ 1/2 < ⟪direction b e h q, e⟫_ℝ := by
  obtain ⟨hv, hs, hi⟩ := trial_size b e he h q
  unfold direction
  refine ⟨norm_unit _ (norm_pos_iff.mp hv), ?_⟩
  rw [real_inner_smul_left, ← div_eq_inv_mul, lt_div_iff₀ hv]
  linarith only [hs, hi]

private theorem unit_normal [FiniteDimensional ℝ E] (S : Submodule ℝ E) (hS : S ≠ ⊤) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ w ∈ S, ⟪w, u⟫_ℝ = 0 := by
  have hm : Sᗮ ≠ ⊥ := fun h => hS (Submodule.orthogonal_eq_bot_iff.mp h)
  have he : ∃ u ∈ Sᗮ, u ≠ 0 := by
    by_contra! bad
    apply hm
    exact le_antisymm (fun u hu => by rw [bad u hu]; exact Submodule.zero_mem _) bot_le
  obtain ⟨u, hu, hne⟩ := he
  exact ⟨‖u‖⁻¹ • u, norm_unit _ hne, Sᗮ.smul_mem _ hu⟩

/-- A single direction works for all the specified proper subspaces. -/
theorem simultaneous [FiniteDimensional ℝ E] (b : OrthonormalBasis (Fin k) ℝ E)
    (e : E) (he : ‖e‖ = 1) (h : ℕ) (S : Fin h → Submodule ℝ E) (hS : ∀ j, S j ≠ ⊤) :
    ∃ q, ∀ j w, w ∈ S j → radius k h / 2 ≤ ‖direction b e h q - w‖ := by
  choose u hu hperp using fun j => unit_normal (S j) (hS j)
  obtain ⟨q, hq⟩ := trial_separates b e h u hu
  obtain ⟨hv, hs, _⟩ := trial_size b e he h q
  refine ⟨q, ?_⟩
  intro j w hw
  have hi := abs_real_inner_le_norm (direction b e h q - w) (u j)
  rw [inner_sub_left, hperp j w hw, sub_zero, hu, mul_one] at hi
  refine le_trans ?_ hi
  simp only [direction, real_inner_smul_left, ← div_eq_inv_mul, abs_div, abs_of_pos hv,
    le_div_iff₀ hv]
  calc
    radius k h / 2 * ‖trial b e h q‖ ≤ radius k h / 2 * 2 :=
      mul_le_mul_of_nonneg_left (hs.trans (by norm_num)) (half_pos (radius_pos _ _)).le
    _ = radius k h := by ring
    _ ≤ _ := hq j

/-- The finite set is fixed before the subspaces are chosen. All its
directions have positive first component for the pole `e = b 0`. -/
theorem finite_directions_exact [FiniteDimensional ℝ E] (b : OrthonormalBasis (Fin k) ℝ E)
    (e : E) (he : ‖e‖ = 1) (h : ℕ) :
    ∃ D : Finset E, D.card ≤ (2*k)^h ∧
      (∀ v ∈ D, ‖v‖ = 1 ∧ 1/2 < ⟪v, e⟫_ℝ) ∧
      ∀ S : Fin h → Submodule ℝ E, (∀ j, S j ≠ ⊤) →
        ∃ v ∈ D, ∀ j w, w ∈ S j → radius k h / 2 ≤ ‖v - w‖ := by
  classical
  refine ⟨Finset.univ.image (direction b e h), ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp [Fintype.card_prod, mul_comm]
  · intro v hv
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv
    exact direction_unit_positive b e he h q
  · intro S hS
    obtain ⟨q, hq⟩ := simultaneous b e he h S hS
    exact ⟨direction b e h q, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩, hq⟩

/-- One set works uniformly for every number of forbidden spaces up to `h`. -/
theorem finite_directions [FiniteDimensional ℝ E] (b : OrthonormalBasis (Fin k) ℝ E)
    (e : E) (he : ‖e‖ = 1) (h : ℕ) :
    ∃ D : Finset E, D.card ≤ (2*k)^h ∧
      (∀ v ∈ D, ‖v‖ = 1 ∧ 1/2 < ⟪v, e⟫_ℝ) ∧
      ∀ n ≤ h, ∀ S : Fin n → Submodule ℝ E, (∀ j, S j ≠ ⊤) →
        ∃ v ∈ D, ∀ j w, w ∈ S j → radius k h / 2 ≤ ‖v - w‖ := by
  obtain ⟨D, hc, hp, hs⟩ := finite_directions_exact b e he h
  refine ⟨D, hc, hp, ?_⟩
  intro n hn S hS
  have hb : (⊥ : Submodule ℝ E) ≠ ⊤ := by
    intro hb
    have hem : e ∈ (⊥ : Submodule ℝ E) := by rw [hb]; exact Submodule.mem_top
    have he0 : e = 0 := (Submodule.mem_bot ℝ).mp hem
    simp [he0] at he
  let W : Fin h → Submodule ℝ E := fun j => if hj : j.val < n then S ⟨j.val, hj⟩ else ⊥
  have hW : ∀ j, W j ≠ ⊤ := by
    intro j
    unfold W
    split
    · exact hS _
    · exact hb
  obtain ⟨v, hv, hv'⟩ := hs W hW
  refine ⟨v, hv, ?_⟩
  intro j w hw
  apply hv' (Fin.castLE hn j) w
  simpa [W, j.isLt] using hw

end

end SharpLN.FlagDirections
