module

public import SharpLN.MonomialCharts
public import SharpLN.WallMargins
public import SharpLN.AnnularProduct
import Mathlib.Tactic.Linarith

/-!
# Holomorphic charts over affine log walls

The last output uses positive log modulus, whereas the base
and all inputs use negative log modulus. Counting edges give
true annuli or punctures. No Laurent coefficient enters a
bound on a differential rule.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Walls

noncomputable section

variable {n : ℕ}

open MonomialChart

abbrev Index (n : ℕ) := Option (Fin n)

/-- Signed log moduli for a point of the target. -/
def target (x : Index n → ℝ) : Point n := (fun i => -x (some i), x none)

/-- All parameters use depth from the outer circle. -/
def depth (x : Index n → ℝ) : Point n := (fun i => -x (some i), -x none)

def encode (x : Point n) : Index n → ℝ
  | some j => -x.1 j
  | none => x.2

@[simp] theorem target_encode (x : Point n) : target (encode x) = x := by
  simp [target, encode]

@[simp] theorem encode_target (x : Index n → ℝ) : encode (target x) = x := by
  funext i; cases i <;> simp [encode, target]

@[simp] theorem depth_vector (x : Point n) : depth (-vector x) = x := by
  simp [depth, vector]

@[simp] theorem vector_depth (x : Index n → ℝ) : vector (depth x) = -x := by
  funext i; cases i <;> rfl

variable {A : ℤ} (D : Chart n A A)

theorem Chart.integral (i : Index n) : Bounded (fun x => encode (D.map x) i) A := by
  cases i with
  | none => exact D.vertical_bound
  | some j => exact (D.horizontal_bound j).neg

/-- All constants are positive after exponentiation. -/
theorem Chart.to_monomial :
    ∃ T : MonomialChart (Index n), (∀ i j, |T.exponent i j| ≤ A) ∧
      Function.Injective T.affine ∧ ∀ x, T.affine x = encode (D.map (depth x)) := by
  choose b k hk he using D.integral
  let T : MonomialChart (Index n) := ⟨b, fun i j => -k i j⟩
  have ha (x) : T.affine x = encode (D.map (depth x)) := by
    funext i
    change b i + ∑ j, ((-k i j : ℤ) : ℝ) * x j = _
    dsimp only at he
    rw [he, vector_depth]
    simp only [Int.cast_neg, Pi.neg_apply, mul_neg, neg_mul]
  refine ⟨T, fun i j => by simpa [T] using hk i j, ?_, ha⟩
  intro x y h
  rw [ha, ha] at h
  have hd := D.injective (show D.map (depth x) = D.map (depth y) from by
    simpa using congrArg target h)
  simpa using congrArg vector hd

def Edge.inner : Edge → ℝ
  | .ray => 0
  | .segment t _ => Real.exp (-t)

theorem Edge.inner_bounds (e : Edge) : 0 ≤ e.inner ∧ e.inner < 1 := by
  cases e with
  | ray => exact ⟨le_rfl, zero_lt_one⟩
  | segment t ht => exact ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩

theorem Edge.log_closed (e : Edge) {z : ℂ} (hz : z ≠ 0) :
    -Real.log ‖z‖ ∈ e.range ↔ ‖z‖ ≤ 1 ∧ e.inner ≤ ‖z‖ := by
  have hp := norm_pos_iff.mpr hz
  have h₁ : 0 ≤ -Real.log ‖z‖ ↔ ‖z‖ ≤ 1 := by
    rw [neg_nonneg, Real.log_nonpos_iff hp.le]
  cases e with
  | ray => simpa [range, inner] using h₁
  | segment t ht =>
    change 0 ≤ -Real.log ‖z‖ ∧ -Real.log ‖z‖ ≤ t ↔ _
    rw [h₁, neg_le, Real.le_log_iff_exp_le hp]
    rfl

theorem Edge.log_open (e : Edge) {z : ℂ} (hz : z ≠ 0) (h : ℝ) :
    -Real.log ‖z‖ ∈ e.openRange h ↔ ‖z‖ < Real.exp h ∧ e.inner < Real.exp h * ‖z‖ := by
  have hp := norm_pos_iff.mpr hz
  have h₁ : -h < -Real.log ‖z‖ ↔ ‖z‖ < Real.exp h := by
    rw [neg_lt_neg_iff, Real.log_lt_iff_lt_exp hp]
  cases e with
  | ray => simpa [openRange, inner, mul_pos (Real.exp_pos h) hp] using h₁
  | segment t ht =>
    change -h < -Real.log ‖z‖ ∧ -Real.log ‖z‖ < t + h ↔
      ‖z‖ < Real.exp h ∧ Real.exp (-t) < Real.exp h * ‖z‖
    rw [h₁, ← Real.lt_log_iff_exp_lt (mul_pos (Real.exp_pos _) hp),
      Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_exp]
    constructor <;> rintro ⟨h₂, h₃⟩ <;> exact ⟨h₂, by linarith⟩

def logarithmic {ι : Type*} [Fintype ι] (e : ι → Edge) : Annular.Product ι where
  euler := Finset.univ
  inner i := (e i).inner
  nonneg i _ := (e i).inner_bounds.1
  le_one i _ := (e i).inner_bounds.2.le

theorem mem_counting {ι : Type*} [Fintype ι] (e : ι → Edge) (z : ι → ℂ) :
    z ∈ (logarithmic e).K 1 ↔ (∀ i, z i ≠ 0) ∧ ∀ i, -logs z i ∈ (e i).range := by
  constructor
  · intro hz
    have hn (i) := hz.2 i (Finset.mem_univ _)
    exact ⟨fun i => (hn i).1, fun i => ((e i).log_closed (hn i).1).mpr
      ⟨hz.1 i, by simpa [logarithmic] using (hn i).2⟩⟩
  · rintro ⟨hn, he⟩
    have hh (i) := ((e i).log_closed (hn i)).mp (he i)
    exact ⟨fun i => (hh i).1, fun i _ => ⟨hn i, by simpa [logarithmic] using (hh i).2⟩⟩

theorem mem_buffer {ι : Type*} [Fintype ι] (e : ι → Edge) (z : ι → ℂ) (h : ℝ) :
    z ∈ (logarithmic e).P (Real.exp h) ↔
      (∀ i, z i ≠ 0) ∧ ∀ i, -logs z i ∈ (e i).openRange h := by
  constructor
  · intro hz
    have hn (i) := Annular.Product.nonzero hz (Finset.mem_univ i)
    exact ⟨hn, fun i => ((e i).log_open (hn i) h).mpr ⟨hz.1 i, hz.2 i (Finset.mem_univ _)⟩⟩
  · rintro ⟨hn, he⟩
    have hh (i) := ((e i).log_open (hn i) h).mp (he i)
    exact ⟨fun i => (hh i).1, fun i _ => (hh i).2⟩

def Chart.edges : Index n → Edge
  | some i => D.horizontal i
  | none => D.vertical

def Chart.product := logarithmic D.edges

theorem Chart.counting (z : Index n → ℂ) :
    z ∈ D.product.K 1 ↔ (∀ i, z i ≠ 0) ∧ depth (logs z) ∈ box D.horizontal D.vertical := by
  rw [product, mem_counting]
  exact and_congr_right fun _ => ⟨fun h => ⟨fun i => h (some i), h none⟩,
    fun h i => by cases i with | some j => exact h.1 j | none => exact h.2⟩

theorem Chart.buffer (z : Index n → ℂ) (h : ℝ) :
    z ∈ D.product.P (Real.exp h) ↔ (∀ i, z i ≠ 0) ∧ depth (logs z) ∈ D.enlarged h := by
  rw [product, mem_buffer]
  exact and_congr_right fun _ => ⟨fun v => ⟨fun i => v (some i), v none⟩,
    fun v i => by cases i with | some j => exact v.1 j | none => exact v.2⟩

/-- Parameter domain and monomial lift of a single integral piece. -/
structure Patch (n : ℕ) (A : ℤ) where
  domain : Chart n A A
  coords : MonomialChart (Index n)
  bounded : ∀ i j, |coords.exponent i j| ≤ A
  injective : Function.Injective coords.affine
  affine : ∀ x, coords.affine x = encode (domain.map (depth x))

def Chart.patch : Patch n A where
  domain := D
  coords := D.to_monomial.choose
  bounded := D.to_monomial.choose_spec.1
  injective := D.to_monomial.choose_spec.2.1
  affine := D.to_monomial.choose_spec.2.2

namespace Patch

variable (U : Patch n A)

theorem log_map {z : Index n → ℂ} (hz : ∀ i, z i ≠ 0) :
    target (logs (U.coords.map z)) = U.domain.map (depth (logs z)) := by
  rw [U.coords.map_logs hz, U.affine, target_encode]

theorem lift {z : Index n → ℂ} (hz : ∀ i, z i ≠ 0)
    (hu : target (logs z) ∈ U.domain.image) :
    ∃ v ∈ U.domain.product.K 1, U.coords.map v = z := by
  obtain ⟨x, hx, he⟩ := hu
  have h : U.coords.affine (-vector x) = logs z := by
    rw [U.affine, depth_vector, he, encode_target]
  obtain ⟨v, hv, ha, hb⟩ := U.coords.lift U.injective hz h
  refine ⟨v, (U.domain.counting v).mpr ⟨hv, ?_⟩, hb⟩
  rwa [ha, depth_vector]

theorem lift_positive {y : Index n → ℝ} (hy : target y ∈ U.domain.image) :
    ∃ x : Index n → ℝ, positive x ∈ U.domain.product.K 1 ∧
      U.coords.map (positive x) = positive y := by
  obtain ⟨z, hz, he⟩ := hy
  refine ⟨-vector z, (U.domain.counting _).mpr ⟨fun i => by simp [positive], ?_⟩, ?_⟩
  · rwa [logs_positive, depth_vector]
  · rw [U.coords.map_positive, U.affine, depth_vector, he, encode_target]

theorem image :
    U.coords.map '' U.domain.product.K 1 =
      {z | (∀ i, z i ≠ 0) ∧ target (logs z) ∈ U.domain.image} := by
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hn, ha⟩ := (U.domain.counting _).mp hv
    exact ⟨U.coords.map_ne hn, depth (logs v), ha, (U.log_map hn).symm⟩
  · exact fun h => U.lift h.1 h.2

theorem regular {h : ℝ} {z : Index n → ℂ} (hz : z ∈ U.domain.product.P (Real.exp h)) :
    AnalyticAt ℂ U.coords.map z ∧ Function.Bijective (fderiv ℂ U.coords.map z) := by
  have hn := ((U.domain.buffer z h).mp hz).1
  exact ⟨U.coords.analytic hn, U.coords.bijective U.injective hn⟩

end Patch

def base (z : Index n → ℂ) : Fin n → ℂ := fun i => z (some i)

theorem Patch.enlargement {M : ℤ} (U : Patch n (bound n M)) (e : Edges n)
    (hD : ∀ x ∈ U.domain.image, x.1 ∈ rectangle e)
    {h τ : ℝ} (hM : 0 ≤ M) (hh : 0 < h) (ht : 0 < τ)
    {z : Index n → ℂ} (hz : z ∈ U.domain.product.P (Real.exp (margin n M h τ))) :
    let w := U.coords.map z
    base w ∈ (logarithmic e).P (Real.exp h) ∧ w none ≠ 0 ∧ ∃ y ∈ U.domain.image,
      ∀ O : Wall n, (∀ j, |O.slope j| ≤ M) →
        |residual O (target (logs w)) - residual O y| < τ := by
  obtain ⟨hn, ha⟩ := (U.domain.buffer z _).mp hz
  have he := U.domain.enlargement e hD hM hh ht ha
  rw [← U.log_map hn] at he
  exact ⟨(mem_buffer _ _ _).mpr ⟨fun i => U.coords.map_ne hn (some i), he.1⟩,
    U.coords.map_ne hn none, he.2⟩

end

end SharpLN.Walls
