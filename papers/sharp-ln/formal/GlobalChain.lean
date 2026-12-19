module

public import FixedRestriction
public import SharpLN.FirstOrder
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Polynomial outputs of a chain on the unit disc

A little room beyond the closed unit disc suffices for individual
definability. Compactness supplies the bound on the enlarged chain.
The graph charge here is allowed to depend on the chain and the radius.
-/

@[expose] public section
noncomputable section
open Set
namespace Pfaffian.Fixed
open SharpLN SharpLN.LN
set_option autoImplicit false

private def disc (r : ℝ) : Cell 1 := .snoc .nil (.disc r)

private lemma disc_mem {r : ℝ} (hr : 0 ≤ r) {z : Space 1} (hz : z ∈ (disc r).domain) :
    ‖z 0‖ < r := by
  have h : ‖z 0‖ < ‖(r:ℂ)‖ := hz.2
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] using h

private lemma disc_real (x : RealSpace 1) : x ∈ (disc 1).realDomain ↔ x 0 ∈ G := by
  change (_ ∈ univ ∧ ‖(x 0 : ℂ)‖ < ‖(↑(1:ℝ):ℂ)‖ ∧ True) ↔ _
  simp [Complex.norm_real,Real.norm_eq_abs,abs_lt,G]

private lemma disc_budget {r : ℝ} (hr : 0 < r) : ∃ n, (disc r).budget n := by
  obtain ⟨n,hn⟩ := exists_nat_ge ‖(r:ℂ)‖
  refine ⟨1+1+n,fun _ _ => ?_,1,n,le_rfl,fun _ _ => hn,le_rfl⟩
  exact Complex.ofReal_ne_zero.mpr hr.ne'

private lemma bounded_states {m : ℕ} {u : ℂ → Space m} {r : ℝ}
    (h : ∀ z, ‖z‖ ≤ r → ∀ i, ContinuousAt (fun w => u w i) z) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ z, ‖z‖ ≤ r → ∀ i, ‖u z i‖ ≤ b := by
  have hc : ContinuousOn u (Metric.closedBall 0 r) := by
    intro z hz
    exact (continuousAt_pi.mpr (h z (mem_closedBall_zero_iff.mp hz))).continuousWithinAt
  obtain ⟨b,hb⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn hc
  exact ⟨max b 0,le_max_right _ _,fun z hz i =>
    (norm_le_pi_norm _ i).trans ((hb z (mem_closedBall_zero_iff.mpr hz)).trans (le_max_left _ _))⟩

lemma unit_graph {m : ℕ} (u : ℂ → Space m) (D : Fin m → MvPolynomial (Fin m) ℂ)
    {r : ℝ} (hr : 1 < r)
    (hd : ∀ z, ‖z‖ ≤ r → ∀ i, HasDerivAt (fun w => u w i) (MvPolynomial.eval (u z) (D i)) z)
    (P : MvPolynomial (Fin m) ℂ) (g : ℝ → ℝ)
    (he : ∀ x : ℝ, |x| < r → MvPolynomial.eval (u x) P = (g x : ℂ)) :
    (univ : Set ℝ).Definable Model.language (functionGraph G g) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  obtain ⟨b,hb,hu⟩ := bounded_states (fun z hz i => (hd z hz i).continuousAt)
  let H : Chain (disc r) m := {
    value := fun z => u (z 0)
    rule := fun i _ => MvPolynomial.C (r:ℂ) * D i
    supBound := b
    sup_nonneg := hb
    bounded := fun z hz i => hu _ (disc_mem hr0.le hz).le i
    analytic := by
      intro z hz i
      let L : Space 1 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
      have h : DifferentiableOn ℂ (fun w => u w i) {w | ‖w‖ < r} :=
        fun w hw => (hd w hw.le i).differentiableAt.differentiableWithinAt
      have hL : AnalyticAt ℂ (fun w => u w i) (L z) :=
        h.analyticAt ((isOpen_lt continuous_norm continuous_const).mem_nhds (disc_mem hr0.le hz))
      exact hL.comp (L.analyticAt z)
    eqn := by
      intro z hz i j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      have hf : (disc r).frame z 0 = (r:ℂ) := rfl
      simp only [hf,Function.update_self,(hd _ (disc_mem hr0.le hz).le i).deriv,
        MvPolynomial.eval_mul,MvPolynomial.eval_C] }
  let F := fun z : Space 1 => MvPolynomial.eval (u (z 0)) P
  obtain ⟨c,hc⟩ := disc_budget hr0
  obtain ⟨t,ht⟩ := exists_nat_ge ((c:ℝ) + H.weight + (P.totalDegree:ℝ) + SharpLN.Polynomial.norm₁ P)
  obtain ⟨k,hk⟩ := exists_nat_ge ((t:ℝ) + 1 / (1-r⁻¹))
  have hg : GraphBudget (disc 1) r⁻¹ F k := by
    have hext : (disc 1).extend r⁻¹ = disc r := by simp [disc,Cell.extend,Fiber.extend]
    rw [GraphBudget,hext]
    refine ⟨inv_pos.mpr hr0,inv_lt_one_of_one_lt₀ hr,?_,?_,?_,c,t,hc,?_,hk⟩
    · exact ⟨True.intro,fun _ _ => show (↑(1:ℝ):ℂ) ≠ 0 by norm_num⟩
    · exact ⟨True.intro,fun _ _ => Complex.ofReal_im r⟩
    · intro x hx
      have h : |x 0| < r := by
        simpa [liftReal,Real.norm_eq_abs] using disc_mem hr0.le (real_mem_domain _ hx)
      change (MvPolynomial.eval (u (x 0)) P).im = 0
      rw [he _ h,Complex.ofReal_im]
    exact ⟨m,H,P,fun _ _ => rfl,ht⟩
  have eq : graph (disc 1) F = functionGraph G g := by
    ext x
    change (Fin.init x ∈ (disc 1).realDomain ∧ F (liftReal (Fin.init x)) = (x 1 : ℂ)) ↔
      (x 0 ∈ G ∧ g (x 0) = x 1)
    rw [disc_real]
    refine and_congr_right fun hx => ?_
    change MvPolynomial.eval (u (x 0)) P = (x 1 : ℂ) ↔ _
    rw [he (x 0) ((abs_lt.mpr hx).trans hr),Complex.ofReal_inj]
  rw [← eq]
  exact Model.definable_of_cost (.atom (.ln hg))

end Pfaffian.Fixed
