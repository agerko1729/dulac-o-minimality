module

public import SharpLN.LogNoetherian
public import SharpLN.RealComplexification
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalization of constant-radius log-Noetherian cells

The original section 6 graph budget controls the inverse extension
gap. On a product with no point fibers, a diagonal coordinate change
gives an annular chain of the same length. Euler equations are
unchanged. The extended ordinary frame weighs a derivative by
`r / δ`, so its polynomial is multiplied by `δ`. Test polynomials
may have unbounded coefficients. Their degrees do not increase.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN

noncomputable section

variable {n : ℕ}

/-- Constancy is only needed on the enlarged base, and only for the
moduli in an Euler fiber. A point coordinate would require deletion. -/
def Fiber.fixedRadii (F : Fiber n) (S : Set (Space n)) : Prop :=
  match F with
  | .point => False
  | .disc _ => True
  | .punctured r => ∀ x ∈ S, ∀ y ∈ S, ‖r x‖ = ‖r y‖
  | .annulus l r => ∀ x ∈ S, ∀ y ∈ S, ‖l x‖ = ‖l y‖ ∧ ‖r x‖ = ‖r y‖

def Cell.fixedRadii : {n : ℕ} → Cell n → ℝ → Prop
  | _, .nil, _ => True
  | _, .snoc C F, δ => C.fixedRadii δ ∧ F.fixedRadii (C.extend δ).domain

private theorem Fiber.extend_one (F : Fiber n) : F.extend 1 = F := by
  cases F <;> simp [extend]

private theorem Cell.extend_one (C : Cell n) : C.extend 1 = C := by
  induction C with
  | nil => rfl
  | snoc C F ih => simp only [extend, ih, Fiber.extend_one]

/-- Unscaled data for one coordinate. We retain the phase of a disc
radius because the differential frame uses that complex number. -/
structure Axis where
  outer : ℂ
  inner : ℝ
  euler : Bool
  nonneg : 0 ≤ inner
  ordered : inner < ‖outer‖

theorem Axis.pos (a : Axis) : 0 < ‖a.outer‖ := a.nonneg.trans_lt a.ordered

theorem Axis.ne (a : Axis) : a.outer ≠ 0 := norm_pos_iff.mp a.pos

def Axis.contains (a : Axis) (s : ℝ) (t : ℂ) : Prop :=
  ‖t‖ < ‖a.outer‖ / s ∧ (a.euler = true → s * a.inner < ‖t‖)

def Axis.weight (a : Axis) (s : ℝ) (t : ℂ) : ℂ :=
  if a.euler = true then t else a.outer / s

private theorem Axis.nonempty (a : Axis) : ∃ t, a.contains 1 t := by
  obtain ⟨r, h, h'⟩ := exists_between a.ordered
  refine ⟨(r : ℂ), ?_⟩
  rw [contains, Complex.norm_real, Real.norm_of_nonneg (a.nonneg.trans h.le), div_one, one_mul]
  exact ⟨h', fun _ => h⟩

private theorem Fiber.axis {F : Fiber n} {S : Set (Space n)}
    (hf : F.fixedRadii S) {z : Space n} (hz : z ∈ S) (ho : F.orderedAt z) :
    ∃ a : Axis, (∀ x ∈ S, ∀ (s : ℝ), 0 < s → ∀ t, (F.extend s).contains x t ↔ a.contains s t) ∧
      (∀ s t, (F.extend s).weight t = a.weight s t) ∧
      (∀ t, F.positive t ↔ (a.euler = true → 0 < t)) := by
  cases F with
  | point => exact hf.elim
  | disc r =>
    refine ⟨⟨r, 0, false, le_rfl, norm_pos_iff.mpr ho⟩, ?_, by simp [extend, weight, Axis.weight],
      by simp [positive]⟩
    intro x hx s hs t
    simp [extend, contains, Axis.contains, abs_of_pos hs]
  | punctured r =>
    refine ⟨⟨r z, 0, true, le_rfl, norm_pos_iff.mpr ho⟩, ?_, by simp [extend, weight, Axis.weight],
      by simp [positive]⟩
    intro x hx s hs t
    simp [extend, contains, Axis.contains, abs_of_pos hs, hf x hx z hz, norm_pos_iff, and_comm]
  | annulus l r =>
    refine ⟨⟨r z, ‖l z‖, true, ho.1.le, ho.2⟩, ?_, by simp [extend, weight, Axis.weight],
      by simp [positive]⟩
    intro x hx s hs t
    obtain ⟨hl, hr⟩ := hf x hx z hz
    simp [extend, contains, Axis.contains, abs_of_pos hs, hl, hr, and_comm]

/-- Both the original cell and its enlargement are described by the
same axes. The real section keeps both sides of an ordinary disc. -/
structure ProductChart (C : Cell n) (δ : ℝ) where
  axis : Fin n → Axis
  domains : ∀ s, (s = 1 ∨ s = δ) → ∀ z, z ∈ (C.extend s).domain ↔
    ∀ j, (axis j).contains s (z j)
  frame : ∀ s z j, (C.extend s).frame z j = (axis j).weight s (z j)
  realDomain : ∀ x, x ∈ C.realDomain ↔ liftReal x ∈ C.domain ∧
    ∀ j, (axis j).euler = true → 0 < x j

variable {C : Cell n} {δ : ℝ}

theorem ProductChart.domain (D : ProductChart C δ) (z : Space n) :
    z ∈ C.domain ↔ ∀ j, (D.axis j).contains 1 (z j) := by
  simpa only [Cell.extend_one] using D.domains 1 (.inl rfl) z

theorem ProductChart.nonempty (D : ProductChart C δ) : C.domain.Nonempty := by
  choose z hz using fun j => (D.axis j).nonempty
  exact ⟨z, (D.domain z).mpr hz⟩

theorem Cell.productChart (hδ : 0 < δ) (hδ' : δ ≤ 1) (ho : C.orderedOnExtension δ)
    (hf : C.fixedRadii δ) : Nonempty (ProductChart C δ) := by
  induction C with
  | nil =>
    exact ⟨⟨Fin.elim0, by simp [Cell.extend, Cell.domain], fun _ _ j => j.elim0,
      by simp [Cell.realDomain, Cell.domain]⟩⟩
  | @snoc n C F ih =>
    obtain ⟨D⟩ := ih ho.1 hf.1
    obtain ⟨z, hz⟩ := D.nonempty
    have he := C.domain_subset_extend hδ hδ' hz
    obtain ⟨a, ha, hw, hr⟩ := Fiber.axis hf.2 he (ho.2 _ he)
    refine ⟨⟨Fin.snoc D.axis a, ?_, ?_, ?_⟩⟩
    · intro s hs v
      have hs' : 0 < s := hs.elim (fun h => h.symm ▸ zero_lt_one) (fun h => h.symm ▸ hδ)
      have sub : (C.extend s).domain ⊆ (C.extend δ).domain := by
        rcases hs with h | h
        · rw [h, Cell.extend_one]
          exact C.domain_subset_extend hδ hδ'
        · rw [h]
      simp only [Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
      change (Fin.init v ∈ (C.extend s).domain ∧ _) ↔
        (∀ j, (D.axis j).contains s (Fin.init v j)) ∧ _
      rw [← D.domains s hs]
      exact and_congr_right fun h => ha _ (sub h) s hs' _
    · intro s v
      simp only [Fin.forall_fin_succ', Cell.extend, Cell.frame, Fin.snoc_castSucc, Fin.snoc_last]
      exact ⟨D.frame s (Fin.init v), hw s _⟩
    · intro x
      simp only [Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
      change (Fin.init x ∈ C.realDomain ∧ F.contains (liftReal (Fin.init x)) _ ∧ F.positive _) ↔
        (liftReal (Fin.init x) ∈ C.domain ∧ F.contains (liftReal (Fin.init x)) _) ∧
        (∀ j, (D.axis j).euler = true → 0 < Fin.init x j) ∧ _
      rw [D.realDomain, hr]
      exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
        fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

namespace ProductChart

variable (D : ProductChart C δ)

def product : Annular.Product (Fin n) where
  euler := Finset.univ.filter fun j => (D.axis j).euler = true
  inner j := (D.axis j).inner / ‖(D.axis j).outer‖
  nonneg j _ := div_nonneg (D.axis j).nonneg (D.axis j).pos.le
  le_one j _ := (div_le_one (D.axis j).pos).mpr (D.axis j).ordered.le

@[simp] theorem mem_euler (j : Fin n) : j ∈ D.product.euler ↔ (D.axis j).euler = true := by
  simp [product]

/-- From normalized to original coordinates. -/
def scale : Space n →L[ℂ] Space n :=
  ContinuousLinearMap.pi fun j => (D.axis j).outer • ContinuousLinearMap.proj j

@[simp] theorem scale_apply (z : Space n) (j : Fin n) :
    D.scale z j = (D.axis j).outer * z j := rfl

def project (z : Space n) (j : Fin n) : ℂ := z j / (D.axis j).outer

theorem project_diff (x : Space n) : DifferentiableAt ℂ D.project x := by
  apply differentiableAt_pi.mpr
  intro j
  simpa only [project, div_eq_mul_inv] using
    (differentiableAt_apply (𝕜 := ℂ) j x).mul_const (D.axis j).outer⁻¹

@[simp] theorem scale_project (z : Space n) : D.scale (D.project z) = z := by
  funext j
  exact mul_div_cancel₀ _ (D.axis j).ne

@[simp] theorem project_scale (z : Space n) : D.project (D.scale z) = z := by
  funext j
  simp [project, (D.axis j).ne]

theorem scale_bijective : Function.Bijective D.scale :=
  ⟨Function.LeftInverse.injective D.project_scale, Function.RightInverse.surjective D.scale_project⟩

theorem project_injective : Function.Injective D.project :=
  Function.LeftInverse.injective D.scale_project

private theorem axis_scale (a : Axis) {s : ℝ} (hs : 0 < s) (t : ℂ) :
    a.contains s (a.outer * t) ↔ ‖t‖ < 1 / s ∧
      (a.euler = true → a.inner / ‖a.outer‖ < 1 / s * ‖t‖) := by
  have hout : ‖a.outer‖ / s = ‖a.outer‖ * (1 / s) := by ring
  have hin : 1 / s * ‖t‖ * ‖a.outer‖ = ‖a.outer‖ * ‖t‖ / s := by ring
  rw [Axis.contains, norm_mul, hout, mul_lt_mul_iff_right₀ a.pos,
    div_lt_iff₀ a.pos, hin, lt_div_iff₀ hs, lt_div_iff₀ hs, mul_comm s]

theorem scale_domain {s : ℝ} (hs : 0 < s) (he : s = 1 ∨ s = δ) (z : Space n) :
    D.scale z ∈ (C.extend s).domain ↔ z ∈ D.product.P (1 / s) := by
  rw [D.domains s he]
  simp only [scale_apply, axis_scale _ hs, forall_and, Annular.Product.P, Set.mem_ofPred_eq, mem_euler]
  rfl

theorem scale_original (z : Space n) : D.scale z ∈ C.domain ↔ z ∈ D.product.P 1 := by
  simpa only [Cell.extend_one, div_one] using D.scale_domain zero_lt_one (.inl rfl) z

theorem project_original (x : Space n) : D.project x ∈ D.product.P 1 ↔ x ∈ C.domain := by
  rw [← D.scale_original, scale_project]

include D in
theorem isOpen_domain : IsOpen C.domain := by
  have h : C.domain = D.project ⁻¹' D.product.P 1 :=
    Set.ext fun x => (D.project_original x).symm
  rw [h]
  exact (D.product.isOpen_P 1).preimage (continuous_pi fun j => (continuous_apply j).div_const _)

include D in
theorem isOpen_realDomain : IsOpen C.realDomain := by
  have h : C.realDomain = liftReal ⁻¹' C.domain ∩
      {x | ∀ j, (D.axis j).euler = true → 0 < x j} := Set.ext D.realDomain
  rw [h, Set.ofPred_forall]
  refine (D.isOpen_domain.preimage (continuous_pi fun j =>
    Complex.continuous_ofReal.comp (continuous_apply j))).inter (isOpen_iInter_of_finite fun j => ?_)
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_apply j)

end ProductChart

open SharpLN.Polynomial MvPolynomial

variable {N k : ℕ}

theorem Chain.sup_le_weight (G : Chain C N) : G.supBound ≤ G.weight := by
  have h : 0 ≤ ∑ i, ∑ j, ((G.rule i j).totalDegree + norm₁ (G.rule i j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      add_nonneg (Nat.cast_nonneg _) (norm₁_nonneg _)
  unfold weight
  linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) N]

theorem Chain.rule_le_weight (G : Chain C N) (i : Fin N) (j : Fin n) :
    (G.rule i j).totalDegree + norm₁ (G.rule i j) ≤ G.weight := by
  let w := fun i j => (G.rule i j).totalDegree + norm₁ (G.rule i j)
  have hw (i j) : 0 ≤ w i j := add_nonneg (Nat.cast_nonneg _) (norm₁_nonneg _)
  have h₁ : w i j ≤ ∑ j, w i j := Finset.single_le_sum (fun j _ => hw i j) (Finset.mem_univ j)
  have h₂ : (∑ j, w i j) ≤ ∑ i, ∑ j, w i j :=
    Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => hw i j)) (Finset.mem_univ i)
  refine (h₁.trans h₂).trans ?_
  unfold w weight
  linarith [G.sup_nonneg, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) N]

/-- Original presentation assumptions needed to normalize an LN chain.
The inverse radius and the inverse inner-to-outer ratio are absent. -/
structure Chain.Budget (G : Chain (C.extend δ) N) (k : ℕ) : Prop where
  pos : 0 < δ
  lt_one : δ < 1
  gap : 1 / (1 - δ) ≤ k
  cost : G.weight ≤ k

theorem Chain.Budget.two_le {G : Chain (C.extend δ) N} (h : G.Budget k) : 2 ≤ k := by
  have hr : (1 : ℝ) < k :=
    ((lt_div_iff₀ (sub_pos.mpr h.lt_one)).mpr (by linarith [h.pos])).trans_le h.gap
  have hn : 1 < k := by exact_mod_cast hr
  omega

theorem Chain.Budget.sizes {G : Chain (C.extend δ) N} (h : G.Budget k) : n + N ≤ k := by
  exact_mod_cast G.length_le_weight.trans h.cost

theorem Chain.Budget.extension {G : Chain (C.extend δ) N} (h : G.Budget k) :
    1 < 1 / δ ∧ 1 / (1 / δ - 1) ≤ k := by
  have he : 1 < 1 / δ := (lt_div_iff₀ h.pos).mpr (by simpa using h.lt_one)
  refine ⟨he, le_trans ?_ h.gap⟩
  have hint : 1 / (1 / δ - 1) = δ / (1 - δ) := by
    field_simp [h.pos.ne', (sub_pos.mpr h.lt_one).ne']
  rw [hint]
  exact div_le_div_of_nonneg_right h.lt_one.le (sub_nonneg.mpr h.lt_one.le)

namespace ProductChart

variable (D : ProductChart C δ)

def factor (j : Fin n) : ℂ := if j ∈ D.product.euler then 1 else δ

theorem factor_norm (j : Fin n) (hp : 0 < δ) (hd : δ ≤ 1) : ‖D.factor j‖ ≤ 1 := by
  unfold factor
  split
  · exact norm_one.le
  · simpa [abs_of_pos hp] using hd

private theorem scale_update (z : Space n) (j : Fin n) (t : ℂ) :
    D.scale (Function.update z j t) = Function.update (D.scale z) j ((D.axis j).outer * t) := by
  funext i
  by_cases h : i = j
  · subst i; simp
  · simp [Function.update_of_ne h]

theorem normalized_D (hp : 0 < δ) (F : Space n → ℂ) (z : Space n) (j : Fin n)
    (hd : DifferentiableAt ℂ F (D.scale z)) :
    D.product.D j (fun x => F (D.scale x)) z =
      D.factor j * ((C.extend δ).frame (D.scale z) j *
        deriv (fun t => F (Function.update (D.scale z) j t)) (D.scale z j)) := by
  have h := (Annular.coordinate_diff hd j).hasDerivAt
  rw [scale_apply] at h
  have hder := (h.comp (z j) (hasDerivAt_const_mul (D.axis j).outer)).deriv
  simp only [Function.comp_def] at hder
  simp only [Annular.Product.D, scale_update, factor, mem_euler, D.frame, Axis.weight, scale_apply]
  rw [hder]
  split
  · ring
  · have he : (δ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [← mul_assoc (δ : ℂ), mul_div_cancel₀ _ he]
    ring

end ProductChart

/-- Include a polynomial in the states into the polynomial ring on
the independent coordinates and states. -/
def statePoly (p : MvPolynomial (Fin N) ℂ) : Annular.Poly (Fin n) N :=
  p.eval₂ MvPolynomial.C (fun i => X (.inr i))

theorem statePoly_degree (p : MvPolynomial (Fin N) ℂ) :
    (statePoly (n := n) p).totalDegree ≤ p.totalDegree := by
  unfold statePoly
  simpa using degree_subst p (fun i => X (Sum.inr i : Fin n ⊕ Fin N)) (k := 1) (by simp)

theorem statePoly_norm (p : MvPolynomial (Fin N) ℂ) : norm₁ (statePoly (n := n) p) ≤ norm₁ p := by
  unfold statePoly
  simpa using norm₁_subst_le p (fun i => X (Sum.inr i : Fin n ⊕ Fin N)) (L := 1) le_rfl (by simp)

theorem statePoly_eval (p : MvPolynomial (Fin N) ℂ) (z : Space n) (w : Space N) :
    eval (Sum.elim z w) (statePoly p) = eval w p := by
  have he : (eval (Sum.elim z w)).comp MvPolynomial.C = RingHom.id ℂ := by ext a; simp
  rw [statePoly, eval_eval₂, he, eval₂_id]
  simp

/-- No enlargement of the format is required. In particular the
format map `k ↦ k` is primitive recursive. -/
def Chain.normalize (G : Chain (C.extend δ) N) (D : ProductChart C δ) (h : G.Budget k) :
    Annular.Chain D.product (1 / δ) N k := by
  have hin (z : Space n) (hz : z ∈ D.product.P (1 / δ)) : D.scale z ∈ (C.extend δ).domain :=
    (D.scale_domain h.pos (.inr rfl) z).mpr hz
  refine {
    format_ge := h.two_le
    dim_le := by simpa using (Nat.le_add_right n N).trans h.sizes
    length_le := (Nat.le_add_left N n).trans h.sizes
    enlarged := h.extension.1
    gap_le := h.extension.2
    val := G.value ∘ D.scale
    rule := fun j i => MvPolynomial.C (D.factor j) * statePoly (G.rule i j)
    holomorphic := fun z hz => (differentiableAt_pi.mpr fun i =>
      (G.analytic _ (hin z hz) i).differentiableAt).comp z D.scale.differentiableAt
    bounded := fun z hz i => (G.bounded _ (hin z hz) i).trans (G.sup_le_weight.trans h.cost)
    degree_le := ?_
    norm_le := ?_
    ode := ?_
  }
  · intro j i
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (statePoly_degree _).trans (Nat.cast_le (α := ℝ) |>.mp ?_)
    exact (le_add_of_nonneg_right (norm₁_nonneg _)).trans ((G.rule_le_weight i j).trans h.cost)
  · intro j i
    refine (norm₁_mul_le _ _).trans ?_
    rw [norm₁_C]
    calc
      _ ≤ norm₁ (statePoly (n := n) (G.rule i j)) :=
        mul_le_of_le_one_left (norm₁_nonneg _) (D.factor_norm _ h.pos h.lt_one.le)
      _ ≤ norm₁ (G.rule i j) := statePoly_norm _
      _ ≤ _ := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
        ((G.rule_le_weight i j).trans h.cost)
  · intro z hz j i
    have ht := D.normalized_D h.pos (fun x => G.value x i) z j
      (G.analytic _ (hin z hz) i).differentiableAt
    rw [G.eqn _ (hin z hz)] at ht
    simpa only [Annular.onGraph, map_mul, eval_C, statePoly_eval, Function.comp_apply] using ht

namespace ProductChart

variable (D : ProductChart C δ) {d : ℕ}

/-- Linear substitution in the independent variables. The coefficients
of this substitution may be arbitrarily large. -/
def column : Fin n ⊕ Fin N → Annular.Poly (Fin n) N
  | .inl j => MvPolynomial.C (D.axis j).outer * X (.inl j)
  | .inr i => X (.inr i)

def pull (p : Annular.Poly (Fin n) N) : Annular.Poly (Fin n) N :=
  p.eval₂ MvPolynomial.C D.column

theorem pull_degree (p : Annular.Poly (Fin n) N) : (D.pull p).totalDegree ≤ p.totalDegree := by
  have h (j : Fin n ⊕ Fin N) : (D.column j).totalDegree ≤ 1 := by
    cases j with
    | inl j => exact (totalDegree_mul _ _).trans (by simp)
    | inr i => simp [column]
  simpa only [pull, mul_one] using degree_subst p _ h

theorem pull_eval (p : Annular.Poly (Fin n) N) (z : Space n) (v : Space N) :
    eval (Sum.elim z v) (D.pull p) = eval (Sum.elim (D.scale z) v) p := by
  let y := Sum.elim z v
  have h (j : Fin n ⊕ Fin N) : eval y (D.column j) = Sum.elim (D.scale z) v j := by
    cases j <;> simp [column, y]
  have he : (eval y).comp MvPolynomial.C = RingHom.id ℂ := by ext a; simp
  change eval y (eval₂ MvPolynomial.C D.column p) = _
  rw [eval_eval₂, he, funext h, eval₂_id]

def tests (T : Annular.Tests (Fin n) N d) : Annular.Tests (Fin n) N d where
  test j := D.pull (T.test j)
  degree_le j := (D.pull_degree _).trans (T.degree_le j)

end ProductChart

namespace Chain

variable {d : ℕ} (G : Chain (C.extend δ) N) (D : ProductChart C δ)
  (h : G.Budget k) (T : Annular.Tests (Fin n) N d)

/-- A square polynomial system on the original chain. -/
def system (z : Space n) (j : Fin n) : ℂ := Annular.onGraph (T.test j) G.value z

theorem normalize_system :
    (G.normalize D h).system (D.tests T) = G.system T ∘ D.scale := by
  funext z j
  exact D.pull_eval _ _ _

include D h in
theorem system_diff {x : Space n} (hx : x ∈ C.domain) :
    DifferentiableAt ℂ (G.system T) x := by
  let H := G.normalize D h
  have he : G.system T = H.system (D.tests T) ∘ D.project := by
    rw [G.normalize_system D h T]
    funext z
    simp
  rw [he]
  have hp := (D.project_original x).mpr hx
  exact (H.system_diff _ (D.product.K_subset_P H.enlarged (D.product.P_subset_K _ hp))).comp x
    (D.project_diff x)

theorem normalize_regular {x : Space n} (hx : x ∈ C.domain) (hz : G.system T x = 0)
    (hr : Function.Bijective (fderiv ℂ (G.system T) x)) :
    (G.normalize D h).IsRegularZero (D.tests T) (D.project x) := by
  refine ⟨D.product.P_subset_K _ ((D.project_original x).mpr hx), ?_, ?_⟩
  · simpa only [normalize_system, Function.comp_apply, ProductChart.scale_project] using hz
  · have hf : DifferentiableAt ℂ (G.system T) (D.scale (D.project x)) := by
      rw [D.scale_project]
      exact G.system_diff D h T hx
    rw [normalize_system, fderiv_comp _ hf D.scale.differentiableAt,
      D.scale_project, D.scale.fderiv]
    exact hr.comp D.scale_bijective

/-- Real regularity suffices when the original system agrees with
a real germ. Chain states themselves need not be real. -/
theorem normalize_real_regular {f : RealSpace n → RealSpace n} {x : RealSpace n}
    (hx : x ∈ C.realDomain) (he : G.system T ∘ liftReal =ᶠ[nhds x] liftReal ∘ f)
    (hf : DifferentiableAt ℝ f x) (hz : f x = 0)
    (hr : Function.Injective (fderiv ℝ f x)) :
    (G.normalize D h).IsRegularZero (D.tests T) (D.project (liftReal x)) := by
  have hx' := real_mem_domain C hx
  have hder := Annular.complexification_deriv (G.system_diff D h T hx') hf he
  apply G.normalize_regular D h T hx' _ (Annular.bijective_complexification _ _ hder hr)
  exact he.eq_of_nhds.trans (by simp [hz, liftReal, funext_iff])

end Chain

/-- Extract one common differential chain and the polynomial
defining a graph. The nullary convention is realized by an empty
chain and a constant polynomial. -/
theorem GraphBudget.presentation {f : Space n → ℂ} (hg : GraphBudget C δ f k) :
    ∃ (N : ℕ) (G : Chain (C.extend δ) N) (P : MvPolynomial (Fin N) ℂ),
      G.Budget k ∧ P.totalDegree ≤ k ∧ norm₁ P ≤ k ∧
      ∀ z ∈ (C.extend δ).domain, f z = eval (G.value z) P := by
  obtain ⟨hp, hl, _, _, _, c, t, _, hf, hk⟩ := hg
  have hgap : 1 / (1 - δ) ≤ k := (le_add_of_nonneg_left (Nat.cast_nonneg t)).trans hk
  have htk : (t : ℝ) ≤ k := (le_add_of_nonneg_right (by positivity)).trans hk
  by_cases hn : n = 0
  · subst n
    cases C
    simp only [FunctionBudget, ↓reduceIte] at hf
    let G : Chain (Cell.nil.extend δ) 0 := {
      value := fun _ => Fin.elim0
      rule := Fin.elim0
      supBound := 0
      sup_nonneg := le_rfl
      bounded := fun _ _ i => i.elim0
      analytic := fun _ _ i => i.elim0
      eqn := fun _ _ i => i.elim0
    }
    refine ⟨0, G, MvPolynomial.C (f 0), ⟨hp, hl, hgap, by simp [Chain.weight, G]⟩, by simp,
      by simpa using (hf 0 (Set.mem_univ _)).trans htk, ?_⟩
    intro z _
    rw [eval_C, Subsingleton.elim z 0]
  · rw [FunctionBudget, ite_eq_right hn] at hf
    obtain ⟨N, G, P, he, hc⟩ := hf
    have hnrm := norm₁_nonneg P
    have hw := G.sup_nonneg.trans G.sup_le_weight
    have hdeg := Nat.cast_nonneg (α := ℝ) P.totalDegree
    have hc' := Nat.cast_nonneg (α := ℝ) c
    refine ⟨N, G, P, ⟨hp, hl, hgap, by linarith⟩, ?_, by linarith, he⟩
    exact (Nat.cast_le (α := ℝ)).mp (by linarith)

/-- Normalized annular data from the original graph format, with
a representation on the entire enlargement. -/
theorem GraphBudget.normalized {f : Space n → ℂ} (hg : GraphBudget C δ f k)
    (hc : C.fixedRadii δ) :
    ∃ (D : ProductChart C δ) (m : ℕ) (G : Annular.Chain D.product (1 / δ) m k)
      (p : Annular.Poly (Fin n) m), p.totalDegree ≤ k ∧ norm₁ p ≤ k ∧
      ∀ z ∈ D.product.P (1 / δ), f (D.scale z) = Annular.onGraph p G.val z := by
  obtain ⟨D⟩ := Cell.productChart hg.1 hg.2.1.le hg.2.2.1 hc
  obtain ⟨N, G, p, h, hd, hn, he⟩ := hg.presentation
  refine ⟨D, N, G.normalize D h, statePoly p, (statePoly_degree p).trans hd,
    (statePoly_norm p).trans hn, fun z hz => ?_⟩
  exact (he _ ((D.scale_domain h.pos (.inr rfl) z).mpr hz)).trans (statePoly_eval p _ _).symm

end

end SharpLN.LN
