module

public import DiscPolynomials
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # The actual local log-Noetherian graph charge -/

@[expose] public section
noncomputable section
open Set
namespace Pfaffian.Fixed
open SharpLN.LN SharpLN.Polynomial

def smallDisc : Cell 1 := .snoc .nil (.disc (1/16))
def doubleDisc : Cell 1 := .snoc .nil (.disc (1/8))

theorem extend_disc : smallDisc.extend (1/2) = doubleDisc := by
  norm_num [smallDisc,doubleDisc,Cell.extend,Fiber.extend]

theorem disc_domain {z : Space 1} (hz : z ∈ doubleDisc.domain) : ‖z 0‖ < 1/8 := by
  have h : ‖z 0‖ < ‖(1/8:ℂ)‖ := hz.2
  norm_num at h ⊢
  exact h

theorem small_real (x : RealSpace 1) : x ∈ smallDisc.realDomain ↔ x 0 ∈ U := by
  change (_ ∈ univ ∧ ‖(x 0 : ℂ)‖ < ‖(1/16:ℂ)‖ ∧ True) ↔ _
  simp [Complex.norm_real,Real.norm_eq_abs,abs_lt,U,neg_div]

theorem double_real {x : RealSpace 1} (hx : x ∈ doubleDisc.realDomain) :
    x 0 ∈ Ioo (-1/8:ℝ) (1/8) := by
  have h := disc_domain (real_mem_domain doubleDisc hx)
  simpa [liftReal,Complex.norm_real,Real.norm_eq_abs,abs_lt,neg_div] using h

/-- Every local rule has a graph presentation of cost at most 50,
using the same disc and extension ratio. -/
theorem local_budget {q : ℝ → ℝ} (hq : DiscRule q) :
    ∃ F : Space 1 → ℂ, GraphBudget smallDisc (1/2) F 50 ∧
      graph smallDisc F = functionGraph U q := by
  obtain ⟨t,c,ht,ht',hc,hc',w,s,k,b,hreal,hder⟩ := hq
  let u : Fin 4 → ℂ → ℂ := ![w,s,k,b]
  have hd (z : ℂ) (hz : ‖z‖ < 1/8) (i : Fin 4) :
      ‖u i z‖ ≤ 2 ∧ DifferentiableAt ℂ (u i) z ∧
        (1/8:ℂ) * deriv (u i) z = MvPolynomial.eval (fun j => u j z) (rhs t c i) := by
    obtain ⟨hw,hs,hk,hb,dw,ds,dk,db⟩ := hder z hz
    fin_cases i
    · refine ⟨hw.trans (by norm_num),dw.differentiableAt,?_⟩
      simp [u,rhs,term,dw.deriv]
    · refine ⟨hs.le,ds.differentiableAt,?_⟩
      simp [u,rhs,term,ds.deriv]
      ring
    · refine ⟨hk.le,dk.differentiableAt,?_⟩
      simp [u,rhs,term,dk.deriv]
      ring
    refine ⟨hb.trans (by norm_num),db.differentiableAt,?_⟩
    simp [u,rhs,term,db.deriv]
    ring
  let F := fun z : Space 1 => b (z 0)
  let H : Chain doubleDisc 4 := {
    value := fun z i => u i (z 0)
    rule := fun i _ => rhs t c i
    supBound := 2
    sup_nonneg := by norm_num
    bounded := fun z hz i => (hd _ (disc_domain hz) i).1
    analytic := by
      intro z hz i
      let L : Space 1 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
      have h : DifferentiableOn ℂ (u i) {x | ‖x‖ < 1/8} :=
        fun x hx => (hd x hx i).2.1.differentiableWithinAt
      have ha : AnalyticAt ℂ (u i) (L z) :=
        h.analyticAt ((isOpen_lt continuous_norm continuous_const).mem_nhds (disc_domain hz))
      exact ha.comp (L.analyticAt z)
    eqn := by
      intro z hz i j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      have he : doubleDisc.frame z 0 = (1/8:ℂ) := rfl
      simp only [he,Function.update_self]
      exact (hd _ (disc_domain hz) i).2.2 }
  have weight : H.weight ≤ 43 := by
    have hf (i) : (↑(rhs t c i).totalDegree : ℝ) + norm₁ (rhs t c i) ≤ 9 := by
      have hg : (↑(rhs t c i).totalDegree : ℝ) ≤ 7 := by exact_mod_cast rhs_degree t c i
      linarith [rhs_norm ht ht' hc hc' i]
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)
    simp only [Chain.weight,H,Fin.sum_univ_one]
    norm_num at hb ⊢
    linarith
  have hf (x : RealSpace 1) (hx : x ∈ doubleDisc.realDomain) : F (liftReal x) = (q (x 0) : ℂ) :=
    (hreal _ (double_real hx)).2.2.2
  refine ⟨F,?_,?_⟩
  · rw [GraphBudget,extend_disc]
    refine ⟨by norm_num,by norm_num,?_,?_,?_,3,48,?_,?_,by norm_num⟩
    · exact ⟨True.intro,fun _ _ => show (1/16:ℂ) ≠ 0 by norm_num⟩
    · exact ⟨True.intro,fun _ _ => show (1/8:ℂ).im = 0 by norm_num⟩
    · intro x hx
      rw [hf x hx,Complex.ofReal_im]
    · exact ⟨fun _ _ => show (1/8:ℂ) ≠ 0 by norm_num,1,1,le_rfl,
        fun _ _ => show ‖(1/8:ℂ)‖ ≤ (1:ℕ) by norm_num,le_rfl⟩
    refine ⟨4,H,MvPolynomial.X 3,fun z _ => ?_,?_⟩
    · rw [MvPolynomial.eval_X]
      rfl
    rw [MvPolynomial.totalDegree_X,norm₁_X]
    norm_num
    linarith
  ext x
  change (Fin.init x ∈ smallDisc.realDomain ∧ F (liftReal (Fin.init x)) = (x 1 : ℂ)) ↔
    (x 0 ∈ U ∧ q (x 0) = x 1)
  rw [small_real]
  refine and_congr_right fun hx => ?_
  have hy := smallDisc.realDomain_subset_extend (δ := 1/2) (by norm_num) (by norm_num)
    ((small_real _).mpr hx)
  rw [extend_disc] at hy
  rw [hf _ hy,Complex.ofReal_inj]
  rfl

end Pfaffian.Fixed
