module

public import SharpLN.RealCellShape
public import SharpLN.DomainMargins
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Continuing real LN data to the extended real cell

Reality of the radii and the output on the original
real domains suffices. The real identity theorem applies
in all dimensions after freezing the point coordinates.
No format increase is required.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN

open Set Filter Function
open scoped Topology

noncomputable section

variable {n c k t : ℕ} {C : Cell n} {δ : ℝ} {f : Space n → ℂ}

private def embed (C : Cell n) : RealSpace n →L[ℝ] Space n :=
  (ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)).comp C.flatten

theorem FunctionBudget.real_analytic (hf : FunctionBudget C c f t) (hb : C.budget c) :
    AnalyticOnNhd ℝ (fun y => (f (liftReal (C.flatten y))).im) C.realDomain := by
  intro x hx
  by_cases hn : n = 0
  · subst n
    have he : f = fun _ => f 0 := funext (fun x => congrArg f (Subsingleton.elim _ _))
    rw [he]
    exact analyticAt_const
  rw [FunctionBudget,ite_eq_right hn] at hf
  obtain ⟨N,G,p,he,_⟩ := hf
  let L := embed C
  have hx' : L x ∈ C.domain := by
    change liftReal (C.flatten x) ∈ C.domain
    rw [C.flatten_real hx]
    exact real_mem_domain _ hx
  let F := fun z => MvPolynomial.eval (G.value z) p
  have hd : AnalyticAt ℂ F (L x) := AnalyticAt.aeval_mvPolynomial (G.analytic _ hx') p
  have hr : AnalyticAt ℝ (Complex.imCLM ∘ F ∘ L) x :=
    (Complex.imCLM.analyticAt _).comp ((hd.restrictScalars (𝕜 := ℝ)).comp (L.analyticAt x))
  refine hr.congr ?_
  filter_upwards [(Cell.shape_budget hb).near _ hx] with y hy
  exact congrArg Complex.im (he _ (real_mem_domain C hy)).symm

theorem FunctionBudget.propagates (hf : FunctionBudget (C.extend δ) c f t)
    (hp : 0 < δ) (hq : δ ≤ 1) (ho : C.orderedOnExtension δ) (hb : (C.extend δ).budget c)
    (hr : ∀ x ∈ C.realDomain, (f (liftReal x)).im = 0) :
    ∀ x ∈ (C.extend δ).realDomain, (f (liftReal x)).im = 0 := by
  let D := C.extend δ
  have ht := Cell.shape hp hq ho hb
  obtain ⟨x,hx⟩ := ht.connected.1
  have he : (fun y => (f (liftReal (D.flatten y))).im) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [ht.near _ hx] with y hy
    rw [show D.flatten = C.flatten from C.flatten_extend]
    exact hr _ hy
  have ha := (hf.real_analytic hb).eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    (Cell.shape_budget hb).connected.2 (C.realDomain_subset_extend hp hq hx) he
  intro y hy
  simpa only [(C.extend δ).flatten_real hy] using ha hy

theorem Cell.real_propagates (hp : 0 < δ) (hq : δ ≤ 1) (ho : C.orderedOnExtension δ)
    (hb : (C.extend δ).budget c) (hr : C.real) : (C.extend δ).real := by
  induction C generalizing c with
  | nil => exact trivial
  | snoc C F ih =>
    obtain ⟨_,c,u,hc,hu,_⟩ := hb
    refine ⟨ih ho.1 hc hr.1,?_⟩
    have hdiv (z : ℂ) (hz : z.im = 0) : (z / (δ : ℂ)).im = 0 := by simp [Complex.div_im,hz]
    have hmul (z : ℂ) (hz : z.im = 0) : ((δ : ℂ) * z).im = 0 := by simp [Complex.mul_im,hz]
    cases F with
    | point => exact fun _ _ => trivial
    | disc =>
      obtain ⟨x,hx⟩ := (Cell.shape hp hq ho.1 hc).connected.1
      exact fun _ _ => hdiv _ (hr.2 x hx)
    | punctured =>
      exact FunctionBudget.propagates hu hp hq ho.1 hc (fun x hx => hdiv _ (hr.2 _ hx))
    | annulus =>
      obtain ⟨i,j,hl,hu,_⟩ := hu
      have hi := hl.propagates hp hq ho.1 hc (fun x hx => hmul _ (hr.2 _ hx).1)
      have hu := hu.propagates hp hq ho.1 hc (fun x hx => hdiv _ (hr.2 _ hx).2)
      exact fun x hx => ⟨hi x hx,hu x hx⟩

/-- Real graph generators can be specified entirely on
the nominal domain. Complex budgets retain the extension
and ordering requirements of the original format. -/
theorem GraphBudget.of_real (hp : 0 < δ) (hq : δ < 1) (ho : C.orderedOnExtension δ)
    (hc : C.real) (hr : ∀ x ∈ C.realDomain, (f (liftReal x)).im = 0)
    (hC : (C.extend δ).budget c) (hf : FunctionBudget (C.extend δ) c f t)
    (hk : (t : ℝ) + 1 / (1 - δ) ≤ k) : GraphBudget C δ f k :=
  ⟨hp,hq,ho,Cell.real_propagates hp hq.le ho hC hc,hf.propagates hp hq.le ho hC hr,c,t,hC,hf,hk⟩

theorem Cell.real_of_extend (hp : 0 < δ) (hq : δ ≤ 1) (hr : (C.extend δ).real) : C.real := by
  induction C with
  | nil => exact trivial
  | snoc C F ih =>
    exact ⟨ih hr.1,fun x hx => F.realAt_of_extend hp (hr.2 _ (C.realDomain_subset_extend hp hq hx))⟩

theorem GraphBudget.original_iff :
    GraphBudget C δ f k ↔
      0 < δ ∧ δ < 1 ∧ C.orderedOnExtension δ ∧ C.real ∧
      (∀ x ∈ C.realDomain, (f (liftReal x)).im = 0) ∧
      ∃ c t : ℕ, (C.extend δ).budget c ∧ FunctionBudget (C.extend δ) c f t ∧ (t : ℝ) + 1/(1-δ) ≤ k := by
  constructor
  · rintro ⟨hp,hq,ho,hc,hr,hb⟩
    exact ⟨hp,hq,ho,Cell.real_of_extend hp hq.le hc,fun _ hx => hr _ (C.realDomain_subset_extend hp hq.le hx),hb⟩
  · rintro ⟨hp,hq,ho,hc,hr,c,t,hb,hf,hk⟩
    exact GraphBudget.of_real hp hq ho hc hr hb hf hk

end

end SharpLN.LN
