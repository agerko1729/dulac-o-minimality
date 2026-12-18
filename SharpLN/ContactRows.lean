module

public import SharpLN.RankStrata
public import SharpLN.SmoothBoundedExpr

@[expose] public section

/-!
# Polynomial kernel tests and approximate contact rows (§6)

Use the unscaled row for the differential inequality.
Only its vanishing on a tangent vector must have a
polynomial description. Denominators can therefore be
cleared separately for each row.
-/

namespace SharpLN.Presentation

open LN Set Function Filter SmoothSA
open scoped Topology ContDiff

set_option autoImplicit false

noncomputable section

variable {m n d : ℕ} {W : Set (RealSpace m)} {f : RealSpace m → ℝ}
  {g : RealSpace m → RealSpace m}

/-- A single modeled differential with polynomial kernel test. -/
structure ContactRow (W : Set (RealSpace m)) (g : RealSpace m → RealSpace m)
    (f : RealSpace m → ℝ) (d : ℕ) where
  row : RealSpace m → RealSpace m →L[ℝ] ℝ
  test : RealSpace m → RealSpace m → ℝ
  pol : ∀ {σ : Type} {X V : (σ → ℝ) → RealSpace m}, BExprs 1 X → BExprs 1 V →
    BExpr d (fun x => test (X x) (V x))
  ker : ∀ x ∈ W, ∀ v, row x v = 0 ↔ test x v = 0
  smooth : ∀ x ∈ W, ContDiffAt ℝ 1 f x
  cont : ∀ x ∈ W, ContinuousAt row x
  error : ∀ x ∈ W, g x = 0 → ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y - row y‖ ≤ M*‖g y‖

/-- The graph equations on an ambient support and their modeled rows. -/
structure ContactModel (W H : Set (RealSpace m)) (d : ℕ) where
  f : RealSpace m → RealSpace m
  exact : ∀ x ∈ W, x ∈ H ↔ f x = 0
  rows : ∀ i : Fin m, ContactRow W f (fun x => f x i) d

namespace ContactRow

def mono (c : ContactRow W g f d) {e : ℕ} (h : d ≤ e) : ContactRow W g f e :=
  { c with pol := fun hx hv => (c.pol hx hv).mono h }

theorem polynomial (h : BExpr d f) : Nonempty (ContactRow W g f (d+1)) := by
  obtain ⟨p,hp,he⟩ := h
  have hf : f = fun x => MvPolynomial.eval x p := (funext he).symm
  subst f
  let F := fun x => MvPolynomial.eval x p
  have hs : ContDiff ℝ 1 F := (smooth_polynomial p).of_le (by simp)
  refine ⟨⟨fderiv ℝ F,fun x v => fderiv ℝ F x v,?_,fun _ _ _ => Iff.rfl,
    fun _ _ => hs.contDiffAt,fun _ _ => hs.contDiffAt.continuousAt_fderiv one_ne_zero,
    fun _ _ _ => ⟨0,le_rfl,Eventually.of_forall (fun _ => by simp [F])⟩⟩⟩
  intro σ X V hX hV
  have hd (x) : fderiv ℝ F x = Ordinary.gradient p x := (Ordinary.polynomial_deriv p x).fderiv
  simp only [hd,Ordinary.gradient_apply]
  exact BExpr.sum fun i => (BExpr.subst _ ((PathPolynomial.partial_degree _ _).trans hp) hX).mul (hV i)

theorem norm_project_le (e : Fin m ↪ Fin n) (x : RealSpace n) : ‖project e x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => norm_le_pi_norm x (e i)

def preimage (c : ContactRow W g f d) (e : Fin m ↪ Fin n) {S : Set (RealSpace n)}
    (hS : S ⊆ project e ⁻¹' W) {G : RealSpace n → RealSpace n}
    (hG : ∀ x, g (project e x) = project e (G x)) :
    ContactRow S G (f ∘ project e) d where
  row x := (c.row (project e x)).comp (linearProject e)
  test x v := c.test (project e x) (project e v)
  pol hX hV := c.pol (fun i => hX (e i)) (fun i => hV (e i))
  ker x hx v := c.ker _ (hS hx) _
  smooth x hx := (c.smooth _ (hS hx)).comp x (linearProject e).contDiff.contDiffAt
  cont x hx := ((c.cont _ (hS hx)).comp (continuous_project e).continuousAt).clm_comp continuousAt_const
  error x hx he := by
    let p := linearProject e
    have h₀ : g (project e x) = 0 := by rw [hG,he]; rfl
    obtain ⟨M,hM,hm⟩ := c.error _ (hS hx) h₀
    have ht := (continuous_project e).tendsto x
    refine ⟨M*‖p‖,by positivity,?_⟩
    filter_upwards [ht.eventually hm,ht.eventually ((c.smooth _ (hS hx)).eventually (by simp))] with y hm hf
    have hd := ((hf.differentiableAt one_ne_zero).hasFDerivAt.comp y p.hasFDerivAt).fderiv
    change ‖fderiv ℝ (f ∘ project e) y - (c.row (project e y)).comp p‖ ≤ _
    rw [hd,← ContinuousLinearMap.sub_comp]
    rw [hG] at hm
    have hm' := hm.trans (mul_le_mul_of_nonneg_left (norm_project_le e (G y)) hM)
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hm' (norm_nonneg _))).trans_eq (by ring)

end ContactRow

end

end SharpLN.Presentation
