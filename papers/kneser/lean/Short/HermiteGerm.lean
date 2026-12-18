import AbelFormalization.PolynomialGermIdentities
import AbelFormalization.AnalyticGermLocal
import AbelFormalization.HigherDerivatives
import AbelFormalization.LowerDerivativeBounds
import Mathlib.Analysis.Real.Hyperreal
import Mathlib.RingTheory.Ideal.Basic

/-! Evaluating all analytic germs at once along a convergent
parameter sequence into the ultrapower. -/

noncomputable section

namespace AbelFormalization

open Set Filter
open scoped Topology

variable {α σ : Type*} {p : ℕ}

def pullGerms {R : Type*} [CommRing R] {l : Filter α}
    (w : ℕ → α) (hw : Tendsto w atTop l) :
    Germ l R →+* Germ (hyperfilter ℕ : Filter ℕ) R where
  toFun f := f.compTendsto w (hw.mono_left Nat.hyperfilter_le_atTop)
  map_zero' := rfl
  map_one' := rfl
  map_mul' f g := by
    refine Germ.inductionOn₂ f g ?_
    intro F G
    rfl
  map_add' f g := by
    refine Germ.inductionOn₂ f g ?_
    intro F G
    rfl

def hyperGerm (w : ℕ → Fin p → ℝ) (hw : Tendsto w atTop (𝓝 0)) :
    RealAnalyticGerm p →+* Hyperreal :=
  (pullGerms w hw).comp (analyticGermSubring 0).subtype

theorem hyperGerm_const (w : ℕ → Fin p → ℝ) (hw : Tendsto w atTop (𝓝 0)) (c : ℝ) :
    hyperGerm w hw (analyticGermConst 0 c) = Hyperreal.ofReal c := rfl

theorem hyperGerm_bounded (w : ℕ → Fin p → ℝ) (hw : Tendsto w atTop (𝓝 0))
    (g : RealAnalyticGerm p) : ∃ C : ℝ, |hyperGerm w hw g| ≤ Hyperreal.ofReal C := by
  obtain ⟨f,hf,rfl⟩ := exists_analyticGerm_representative g
  refine ⟨|f 0| + 1, ?_⟩
  have hb : ∀ᶠ n in hyperfilter ℕ, |f (w n)| ≤ |f 0| + 1 :=
    ((hf.continuousAt.abs.tendsto.comp hw).eventually_le_const
      (lt_add_one _)).filter_mono Nat.hyperfilter_le_atTop
  rw [abs_le]
  exact ⟨Hyperreal.ofSeq_le_ofSeq.mpr (hb.mono fun _ h => (abs_le.mp h).1),
    Hyperreal.ofSeq_le_ofSeq.mpr (hb.mono fun _ h => (abs_le.mp h).2)⟩

def evalHyperPoly (v : ℕ → σ → ℝ) :
    Germ (hyperfilter ℕ : Filter ℕ) (MvPolynomial σ ℝ) →+* Hyperreal where
  toFun F := Germ.map₂ (fun t P => MvPolynomial.eval t P) (v : Germ (hyperfilter ℕ : Filter ℕ) (σ → ℝ)) F
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall (fun _ => map_zero _))
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall (fun _ => map_one _))
  map_mul' f g := by
    refine Germ.inductionOn₂ f g ?_
    intro F G
    exact Germ.coe_eq.mpr (Eventually.of_forall (fun _ => map_mul _ _ _))
  map_add' f g := by
    refine Germ.inductionOn₂ f g ?_
    intro F G
    exact Germ.coe_eq.mpr (Eventually.of_forall (fun _ => map_add _ _ _))

theorem evalHyperPoly_comp (w : ℕ → Fin p → ℝ) (hw : Tendsto w atTop (𝓝 0))
    (v : ℕ → σ → ℝ) :
    ((evalHyperPoly v).comp (pullGerms w hw)).comp (analyticPolynomialGermHom 0) =
      MvPolynomial.eval₂Hom (hyperGerm w hw) (fun i => Hyperreal.ofSeq (fun n => v n i)) := by
  apply MvPolynomial.ringHom_ext
  · intro C
    obtain ⟨f,hf,rfl⟩ := exists_analyticGerm_representative C
    simp only [RingHom.comp_apply, analyticPolynomialGermHom, MvPolynomial.map_C,
      polynomialGermHom, MvPolynomial.eval₂Hom_C]
    change Hyperreal.ofSeq (fun n => MvPolynomial.eval (v n) (MvPolynomial.C (f (w n)))) =
      Hyperreal.ofSeq (fun n => f (w n))
    simp
  · intro i
    simp only [RingHom.comp_apply, analyticPolynomialGermHom, MvPolynomial.map_X,
      polynomialGermHom, MvPolynomial.eval₂Hom_X']
    change Hyperreal.ofSeq (fun n => MvPolynomial.eval (v n) (MvPolynomial.X i)) =
      Hyperreal.ofSeq (fun n => v n i)
    simp

theorem evalHyperPoly_vanishes (w : ℕ → Fin p → ℝ) (hw : Tendsto w atTop (𝓝 0))
    (v : ℕ → σ → ℝ) (P : MvPolynomial σ (RealAnalyticGerm p))
    (G : (Fin p → ℝ) → MvPolynomial σ ℝ)
    (hG : analyticPolynomialGermHom 0 P = (G : Germ (𝓝 (0 : Fin p → ℝ)) _))
    (hv : ∀ᶠ n in atTop, MvPolynomial.eval (v n) (G (w n)) = 0) :
    MvPolynomial.eval₂Hom (hyperGerm w hw) (fun i => Hyperreal.ofSeq (fun n => v n i)) P = 0 := by
  rw [← evalHyperPoly_comp, RingHom.comp_apply, RingHom.comp_apply, hG]
  exact Germ.coe_eq.mpr (hv.filter_mono Nat.hyperfilter_le_atTop)

theorem IsAbel.eventually_iteratedDeriv_le_one {A : ℝ → ℝ}
    (hA : IsAbel A) {r : ℕ} (hr : 0 < r) :
    ∀ᶠ x in atTop, |iteratedDeriv r A x| ≤ 1 := by
  exact (hA.tendsto_iteratedDeriv_atTop r hr).abs.eventually_le_const (by norm_num)

end AbelFormalization
