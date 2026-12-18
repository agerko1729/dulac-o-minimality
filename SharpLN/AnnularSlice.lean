module

public import SharpLN.AnnularProduct
public import SharpLN.AnnularRecursionBounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Freezing a coordinate and rescaling the slice

Section 4.1 counts slices on a larger product before normalizing
them to size one. Rescaling by `R` divides the inner radii by
`R²`. Only the ordinary differential rules acquire a factor of `R`.
-/

set_option autoImplicit false

namespace SharpLN.Annular

noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- Independent coordinate labels on the slice. -/
abbrev Rest (i : ι) := {j : ι // j ≠ i}

theorem rest_card [Fintype ι] (i : ι) : Fintype.card (Rest i) = Fintype.card ι - 1 := by
  change Fintype.card {j : ι // ¬j = i} = _
  rw [Fintype.card_subtype_compl (fun j => j = i), Fintype.card_subtype_eq]

/-- The frozen coordinate is fixed at `w`. -/
def lift (i : ι) (w c : ℂ) (z : Rest i → ℂ) (j : ι) : ℂ :=
  if h : j = i then w else c * z ⟨j, h⟩

@[simp] theorem lift_same (i : ι) (w c : ℂ) (z : Rest i → ℂ) : lift i w c z i = w := by
  simp [lift]

@[simp] theorem lift_rest (i : ι) (w c : ℂ) (z : Rest i → ℂ) (j : Rest i) :
    lift i w c z j.val = c * z j := by
  simp [lift, j.property]

/-- Inverse coordinate change on the hyperplane. -/
def project (i : ι) (c : ℂ) (z : ι → ℂ) (j : Rest i) : ℂ := z j.val / c

theorem lift_project (i : ι) {c : ℂ} (hc : c ≠ 0) (z : ι → ℂ) :
    lift i (z i) c (project i c z) = z := by
  funext j
  by_cases he : j = i
  · subst j; rw [lift_same]
  · simp [lift, he, project, mul_div_cancel₀ _ hc]

theorem project_lift (i : ι) {c : ℂ} (hc : c ≠ 0) (w : ℂ) (z : Rest i → ℂ) :
    project i c (lift i w c z) = z := by
  funext j
  simp [project, hc]

/-- Product in the normalized slice variables. -/
def Product.slice (A : Product ι) (i : ι) {R : ℝ} (hR : 1 ≤ R) : Product (Rest i) where
  euler := A.euler.subtype (fun j => j ≠ i)
  inner j := A.inner j.val / R ^ 2
  nonneg j hj := div_nonneg (A.nonneg j.val (Finset.mem_subtype.mp hj)) (sq_nonneg _)
  le_one j hj := by
    apply (div_le_one (by positivity)).mpr
    exact (A.le_one j.val (Finset.mem_subtype.mp hj)).trans (one_le_pow₀ hR)

variable {A : Product ι} {R : ℝ}

@[simp] theorem Product.slice_euler (i : ι) (hR : 1 ≤ R) (j : Rest i) :
    j ∈ (A.slice i hR).euler ↔ j.val ∈ A.euler := Finset.mem_subtype

theorem Product.slice_card (i : ι) (hR : 1 ≤ R) :
    (A.slice i hR).euler.card ≤ A.euler.card := by
  rw [Product.slice, Finset.card_subtype]
  exact Finset.card_filter_le _ _

private theorem norm_lift_rest (i : ι) (w : ℂ) (hR : 1 ≤ R) (z : Rest i → ℂ) (j : Rest i) :
    ‖lift i w R z j.val‖ = R * ‖z j‖ := by
  rw [lift_rest, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hR)]

theorem Product.slice_P (i : ι) (hR : 1 ≤ R) (S : ℝ) (w : ℂ)
    (hw : ‖w‖ < S) (hw' : i ∈ A.euler → A.inner i < S * ‖w‖) (z : Rest i → ℂ) :
    z ∈ (A.slice i hR).P (S / R) ↔ lift i w R z ∈ A.P S := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hout (j : Rest i) : ‖z j‖ < S / R ↔ ‖lift i w R z j.val‖ < S := by
    rw [lt_div_iff₀ hp, norm_lift_rest i w hR, mul_comm]
  have hin (j : Rest i) : (A.slice i hR).inner j < S / R * ‖z j‖ ↔
      A.inner j.val < S * ‖lift i w R z j.val‖ := by
    rw [norm_lift_rest i w hR]
    change A.inner j.val / R ^ 2 < S / R * ‖z j‖ ↔ _
    rw [div_lt_iff₀ (by positivity : 0 < R ^ 2)]
    have he : S / R * ‖z j‖ * R ^ 2 = S * (R * ‖z j‖) := by field_simp
    rw [he]
  constructor
  · rintro ⟨ho, hi⟩
    constructor
    · intro j
      by_cases he : j = i
      · subst j; simpa using hw
      · exact (hout ⟨j, he⟩).mp (ho _)
    · intro j hj
      by_cases he : j = i
      · subst j; simpa using hw' hj
      · exact (hin ⟨j, he⟩).mp (hi _ ((Product.slice_euler _ _ _).mpr hj))
  · rintro ⟨ho, hi⟩
    exact ⟨fun j => (hout j).mpr (ho j.val), fun j hj =>
      (hin j).mpr (hi _ ((Product.slice_euler _ _ _).mp hj))⟩

theorem Product.slice_K (i : ι) (hR : 1 ≤ R) (w : ℂ)
    (hw : ‖w‖ ≤ R) (hw' : i ∈ A.euler → w ≠ 0 ∧ A.inner i ≤ R * ‖w‖)
    (z : Rest i → ℂ) : z ∈ (A.slice i hR).K 1 ↔ lift i w R z ∈ A.K R := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hout (j : Rest i) : ‖z j‖ ≤ 1 ↔ ‖lift i w R z j.val‖ ≤ R := by
    rw [norm_lift_rest i w hR, ← mul_le_mul_iff_right₀ hp, mul_one]
  have hin (j : Rest i) : (z j ≠ 0 ∧ (A.slice i hR).inner j ≤ 1 * ‖z j‖) ↔
      lift i w R z j.val ≠ 0 ∧ A.inner j.val ≤ R * ‖lift i w R z j.val‖ := by
    rw [norm_lift_rest i w hR, lift_rest, one_mul]
    have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    change (_ ∧ A.inner j.val / R ^ 2 ≤ _) ↔ _
    rw [div_le_iff₀ (by positivity : 0 < R ^ 2), mul_ne_zero_iff_left hr]
    have he : ‖z j‖ * R ^ 2 = R * (R * ‖z j‖) := by ring
    rw [he]
  constructor
  · rintro ⟨ho, hi⟩
    constructor
    · intro j
      by_cases he : j = i
      · subst j; simpa using hw
      · exact (hout ⟨j, he⟩).mp (ho _)
    · intro j hj
      by_cases he : j = i
      · subst j; simpa using hw' hj
      · exact (hin ⟨j, he⟩).mp (hi _ ((Product.slice_euler _ _ _).mpr hj))
  · rintro ⟨ho, hi⟩
    exact ⟨fun j => (hout j).mpr (ho j.val), fun j hj =>
      (hin j).mpr (hi _ ((Product.slice_euler _ _ _).mp hj))⟩

theorem lift_diff [Fintype ι] (i : ι) (w c : ℂ) (z : Rest i → ℂ) :
    DifferentiableAt ℂ (lift i w c) z := by
  apply differentiableAt_pi.mpr
  intro j
  by_cases h : j = i
  · simp only [lift, dite_eq_left h]
    exact differentiableAt_const _
  · simp only [lift, dite_eq_right h]
    exact (differentiableAt_apply _ z).const_mul _

private theorem lift_update (i : ι) (w c : ℂ) (z : Rest i → ℂ) (j : Rest i) (t : ℂ) :
    lift i w c (Function.update z j t) =
      Function.update (lift i w c z) j.val (c * t) := by
  funext k
  by_cases hk : k = j.val
  · subst k; simp
  rw [Function.update_of_ne hk]
  by_cases hi : k = i
  · subst k; simp
  have h : (⟨k, hi⟩ : Rest i) ≠ j := fun e => hk (congrArg Subtype.val e)
  simp only [lift, dite_eq_right hi, Function.update_of_ne h]

theorem coordinate_diff [Fintype ι] {F : (ι → ℂ) → ℂ} {z : ι → ℂ}
    (hf : DifferentiableAt ℂ F z) (i : ι) :
    DifferentiableAt ℂ (fun t => F (Function.update z i t)) (z i) := by
  have hu : DifferentiableAt ℂ (Function.update z i) (z i) := by
    apply differentiableAt_pi.mpr
    intro j
    by_cases h : j = i
    · subst j; simp only [Function.update_self]; exact differentiableAt_id
    · simp only [Function.update_of_ne h]; exact differentiableAt_const _
  have h : DifferentiableAt ℂ F (Function.update z i (z i)) := by
    rwa [Function.update_eq_self]
  exact h.comp _ hu

/-- Rescaling cancels in every Euler coordinate. -/
theorem Product.slice_D [Fintype ι] (i : ι) (w : ℂ) (hR : 1 ≤ R) (z : Rest i → ℂ)
    (j : Rest i) (F : (ι → ℂ) → ℂ) (hf : DifferentiableAt ℂ F (lift i w R z)) :
    (A.slice i hR).D j (fun t => F (lift i w R t)) z =
      (if j.val ∈ A.euler then 1 else (R : ℂ)) * A.D j.val F (lift i w R z) := by
  have h := (coordinate_diff hf j.val).hasDerivAt
  rw [lift_rest] at h
  have hder := (h.comp (z j) (hasDerivAt_const_mul (R : ℂ))).deriv
  simp only [Function.comp_def] at hder
  simp only [Product.D, Product.slice_euler, lift_update, lift_rest]
  rw [hder]
  split <;> ring

open SharpLN.Polynomial MvPolynomial
open SharpLN.AnnularRecursion

variable {m B : ℕ} {l : ℝ}

/-- The indicated affine substitution does not change chain variables. -/
def column (i : ι) (w c : ℂ) : ι ⊕ Fin m → Poly (Rest i) m
  | .inl j => if h : j = i then C w else C c * X (.inl ⟨j, h⟩)
  | .inr h => X (.inr h)

def slicePoly (p : Poly ι m) (i : ι) (w c : ℂ) : Poly (Rest i) m :=
  p.eval₂ C (column i w c)

theorem slicePoly_degree (p : Poly ι m) (i : ι) (w c : ℂ) :
    (slicePoly p i w c).totalDegree ≤ p.totalDegree := by
  have h (j : ι ⊕ Fin m) : (column i w c j).totalDegree ≤ 1 := by
    cases j with
    | inr h => simp [column]
    | inl j =>
      by_cases hj : j = i
      · simp [column, hj]
      · simp only [column, dite_eq_right hj]
        exact (totalDegree_mul _ _).trans (by simp)
  simpa only [slicePoly, mul_one] using degree_subst p _ h

theorem slicePoly_norm (p : Poly ι m) (i : ι) {w c : ℂ} {K : ℝ} (hK : 1 ≤ K)
    (hw : ‖w‖ ≤ K) (hc : ‖c‖ ≤ K) :
    norm₁ (slicePoly p i w c) ≤ norm₁ p * K ^ p.totalDegree := by
  apply norm₁_subst_le _ _ hK
  intro j
  cases j with
  | inr h => simpa only [column, norm₁_X] using hK
  | inl j =>
    by_cases hj : j = i
    · simpa only [column, dite_eq_left hj, norm₁_C] using hw
    · simp only [column, dite_eq_right hj]
      exact (norm₁_mul_le _ _).trans (by simpa only [norm₁_C, norm₁_X, mul_one] using hc)

theorem slicePoly_eval (p : Poly ι m) (i : ι) (w c : ℂ) (z : Rest i → ℂ)
    (G : (ι → ℂ) → Fin m → ℂ) :
    onGraph (slicePoly p i w c) (G ∘ lift i w c) z = onGraph p G (lift i w c z) := by
  let y := Sum.elim z (G (lift i w c z))
  have h (j : ι ⊕ Fin m) : eval y (column i w c j) = Sum.elim (lift i w c z) (G (lift i w c z)) j := by
    cases j with
    | inl j => by_cases hj : j = i <;> simp [column, lift, hj, y]
    | inr j => simp [column, y]
  have he : (eval y).comp C = RingHom.id ℂ := by ext a; simp
  change eval y (eval₂ C (column i w c) p) = _
  rw [eval_eval₂, he, funext h, eval₂_id]
  rfl

theorem scaled_norm_le_growth (p : Poly ι m) (i : ι) {c w a : ℂ}
    (hc : ‖c‖ ≤ 2) (hw : ‖w‖ ≤ 2) (ha : ‖a‖ ≤ 2) (hB : 2 ≤ B)
    (hd : p.totalDegree ≤ B) (hn : norm₁ p ≤ B) :
    norm₁ (C a * slicePoly p i w c) ≤ growth B := by
  have hb : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have ht : 2 ≤ 10 ^ 8 * (B : ℝ) := by linarith
  calc
    _ ≤ norm₁ (C a : Poly (Rest i) m) * norm₁ (slicePoly p i w c) := norm₁_mul_le _ _
    _ ≤ 2 * (norm₁ p * 2 ^ p.totalDegree) := by
      rw [norm₁_C]
      exact mul_le_mul ha (slicePoly_norm p i (by norm_num) hw hc) (norm₁_nonneg _) (by positivity)
    _ ≤ 2 * ((B : ℝ) * 2 ^ B) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hn (pow_le_pow_right₀ (by norm_num) hd) (by positivity) (by positivity))
        (by positivity)
    _ ≤ (10 ^ 8 * (B : ℝ)) ^ (B + 1) := by
      rw [pow_succ', ← mul_assoc]
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) ht B) (by positivity)
        (by positivity)
    _ ≤ _ := small_power_le_growth hB (by omega) (by positivity) le_rfl

variable [Fintype ι]

/-- Original rules and chain entries restrict to a genuine chain
on the normalized slice, at the format used in the recursion. -/
def Chain.slice (G : Chain A l m B) (i : ι) (w : ℂ) (hR : 1 ≤ R)
    (hR' : R ≤ 1 + 6 * margin B) (hw : ‖w‖ ≤ R)
    (hw' : i ∈ A.euler → w ≠ 0 ∧ A.inner i ≤ R * ‖w‖) :
    Chain (A.slice i hR) (l / R) m (growth B) := by
  have hB := G.format_ge
  have hp := margin_pos hB
  have hl : R < l := by linarith [extension_room hB G.enlarged G.gap_le]
  have hc : ‖(R : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hR)]
    linarith [margin_small hB]
  have hw₂ : ‖w‖ ≤ 2 := by linarith [margin_small hB]
  have hin (z : Rest i → ℂ) (hz : z ∈ (A.slice i hR).P (l / R)) :
      lift i w R z ∈ A.P l :=
    (Product.slice_P i hR l w (hw.trans_lt hl) (fun hj =>
      (hw' hj).2.trans_lt (mul_lt_mul_of_pos_right hl (norm_pos_iff.mpr (hw' hj).1))) z).mp hz
  have room := rescaled_extension hB G.enlarged G.gap_le (zero_lt_one.trans_le hR) hR'
  refine {
    format_ge := hB.trans (le_growth B)
    dim_le := ?_
    length_le := G.length_le.trans (le_growth B)
    enlarged := by linarith [room.1]
    gap_le := room.2.trans ?_
    val := G.val ∘ lift i w R
    rule := fun j h => C (if j.val ∈ A.euler then 1 else (R : ℂ)) *
      slicePoly (G.rule j.val h) i w R
    holomorphic := fun z hz => (G.holomorphic _ (hin z hz)).comp z (lift_diff _ _ _ z)
    bounded := fun z hz h => (G.bounded _ (hin z hz) h).trans (Nat.cast_le.mpr (le_growth B))
    degree_le := ?_
    norm_le := ?_
    ode := ?_
  }
  · rw [rest_card]
    exact (Nat.sub_le _ _).trans (G.dim_le.trans (le_growth B))
  · exact_mod_cast (data_sizes hB).2.1
  · intro j h
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (slicePoly_degree _ _ _ _).trans ((G.degree_le _ _).trans (le_growth B))
  · intro j h
    apply scaled_norm_le_growth _ _ hc hw₂ _ hB (G.degree_le _ _) (G.norm_le _ _)
    split
    · norm_num
    · exact hc
  · intro z hz j h
    have hd := differentiableAt_pi.mp (G.holomorphic _ (hin z hz)) h
    have he := Product.slice_D (A := A) i w hR z j (fun x => G.val x h) hd
    rw [G.ode _ (hin z hz), ← slicePoly_eval] at he
    simpa only [onGraph, map_mul, eval_C, Function.comp_apply] using he

/-- Keep any ordered choice of the rows. The degree does not increase
even if a test has large coefficients. -/
def Tests.slice {d : ℕ} (T : Tests ι m d) (i : ι) (w c : ℂ) (pick : Rest i → ι) :
    Tests (Rest i) m d where
  test j := slicePoly (T.test (pick j)) i w c
  degree_le j := (slicePoly_degree _ _ _ _).trans (T.degree_le (pick j))

theorem Chain.slice_system {d : ℕ} (G : Chain A l m B) (T : Tests ι m d)
    (i : ι) (w : ℂ) (hR : 1 ≤ R) (hR' : R ≤ 1 + 6 * margin B) (hw : ‖w‖ ≤ R)
    (hw' : i ∈ A.euler → w ≠ 0 ∧ A.inner i ≤ R * ‖w‖) (pick : Rest i → ι) :
    (G.slice i w hR hR' hw hw').system (T.slice i w R pick) =
      (fun z j => G.system T (lift i w R z) (pick j)) := by
  funext z j
  exact slicePoly_eval _ _ _ _ _ _

end

end SharpLN.Annular
