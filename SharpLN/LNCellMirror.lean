module

public import SharpLN.AnalyticMirror
public import SharpLN.RealAnalyticLocus
public import SharpLN.LNPointCoordinates
public import SharpLN.LNConnectedFibers
import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-!
# Reflection symmetry of a real LN cell

A real cell asks only that the radius take real values on the
real base. Uniqueness on the whole connected complex base
shows that the radius commutes with conjugation there.
For point fibers we precompose with the coordinate reset.
-/

namespace SharpLN.LN

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n c k : ℕ} {C : Cell n} {f g : Space n → ℂ}

theorem star_lift (x : RealSpace n) : star (liftReal x) = liftReal x := by
  funext i
  simp [liftReal]

theorem Cell.eqOn_complex (hb : C.budget k) (hf : AnalyticOnNhd ℂ f C.domain)
    (hg : AnalyticOnNhd ℂ g C.domain) (he : EqOn (f ∘ liftReal) (g ∘ liftReal) C.realDomain) :
    EqOn f g C.domain := by
  have ha (h : Space n → ℂ) (hh : AnalyticOnNhd ℂ h C.domain) :
      AnalyticOnNhd ℂ (h ∘ C.reset) C.domain := by
    intro z hz
    exact (hh _ (by rwa [reset_mem hz])).comp (C.reset_analytic z)
  obtain ⟨x,hx⟩ := realDomain_nonempty hb
  have hd := real_mem_domain C hx
  have hm : (f ∘ C.reset) =ᶠ[𝓝 (liftReal x)] (g ∘ C.reset) := by
    apply real_germ (ha f hf _ hd) (ha g hg _ hd)
    let r := fun (z : Space n) i => (z i).re
    have hr : Continuous r := continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)
    have htr : Tendsto r (𝓝 (liftReal x)) (𝓝 x) := hr.tendsto _
    filter_upwards [htr.eventually (reset_real_eventually hb hx)] with z hz hi
    have heq : liftReal (r z) = z := funext fun i =>
      Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hi i))
    have hh := he hz
    simp only [Function.comp_apply,← reset_lift,heq] at hh
    exact hh
  have hc := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (ha f hf) (ha g hg)
    (domain_preconnected hb) hd hm
  intro z hz
  simpa only [Function.comp_apply,reset_mem hz] using hc hz

theorem FunctionBudget.representative (h : FunctionBudget C c f k) :
    ∃ g, EqOn f g C.domain ∧ AnalyticOnNhd ℂ g C.domain := by
  by_cases hn : n = 0
  · subst n
    exact ⟨fun _ => f 0,fun x _ => congrArg f (Subsingleton.elim _ _), fun _ _ => analyticAt_const⟩
  rw [FunctionBudget,ite_eq_right hn] at h
  obtain ⟨m,G,p,he,_⟩ := h
  refine ⟨fun z => MvPolynomial.eval (G.value z) p,he,fun x hx => ?_⟩
  exact (AnalyticOnNhd.eval_mvPolynomial p _ (mem_univ _)).comp (AnalyticAt.pi (G.analytic x hx))

theorem FunctionBudget.reflect (h : FunctionBudget C c f k) (hb : C.budget c)
    (hs : MapsTo star C.domain C.domain) (hr : ∀ x ∈ C.realDomain, (f (liftReal x)).im = 0)
    {z : Space n} (hz : z ∈ C.domain) : f (star z) = star (f z) := by
  obtain ⟨g,he,hg⟩ := h.representative
  have hm : AnalyticOnNhd ℂ (star ∘ g ∘ star) C.domain :=
    fun x hx => analytic_mirror (hg _ (hs hx))
  have hh : EqOn g (star ∘ g ∘ star) C.domain := by
    refine Cell.eqOn_complex hb hg hm ?_
    intro x hx
    simp only [Function.comp_apply,star_lift,← he (real_mem_domain C hx)]
    exact (Complex.conj_eq_iff_im.mpr (hr x hx)).symm
  simpa only [Function.comp_apply,star_star,he hz,he (hs hz)] using hh (hs hz)

theorem Cell.star_mem (hb : C.budget k) (hr : C.real) : MapsTo star C.domain C.domain := by
  induction C generalizing k with
  | nil => exact fun _ _ => mem_univ _
  | @snoc n C F ih =>
    obtain ⟨_,_,_,hc,hf,_⟩ := hb
    have h := ih hc hr.1
    intro z hz
    refine ⟨h hz.1,?_⟩
    change F.contains (star (Fin.init z)) (star (z (Fin.last n)))
    cases F with
    | point => simp only [Fiber.contains,show z (Fin.last n) = 0 from hz.2,star_zero]
    | disc r => simpa only [Fiber.contains,norm_star] using hz.2
    | punctured r =>
      have he := FunctionBudget.reflect hf hc h hr.2 hz.1
      simpa [Fiber.contains,he] using hz.2
    | annulus l r =>
      obtain ⟨_,_,hl,hu,_⟩ := hf
      have h₁ := hl.reflect hc h (fun x hx => (hr.2 x hx).1) hz.1
      have h₂ := hu.reflect hc h (fun x hx => (hr.2 x hx).2) hz.1
      simpa only [Fiber.contains,h₁,h₂,norm_star] using hz.2

theorem Cell.star_frame (hb : C.budget k) (hr : C.real) (z : Space n) :
    C.frame (star z) = star (C.frame z) := by
  induction C generalizing k with
  | nil => exact Subsingleton.elim _ _
  | @snoc n C F ih =>
    obtain ⟨_,_,_,hc,_,_⟩ := hb
    obtain ⟨x,hx⟩ := realDomain_nonempty hc
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [frame,Pi.star_apply,Fin.snoc_last]
      cases F with
      | point => simp [Fiber.weight]
      | disc r => exact (Complex.conj_eq_iff_im.mpr (hr.2 x hx)).symm
      | punctured _ | annulus _ _ => rfl
    simpa only [frame,Pi.star_apply,Fin.snoc_castSucc,
      show Fin.init (star z) = star (Fin.init z) from rfl] using congrFun (ih hc hr.1 (Fin.init z)) j

end

end SharpLN.LN
