import Short.DescentInfinity
import Short.Measure
import AbelFormalization.AnalyticGermPolynomialExtraction

/-!
# Contradiction at the last cluster

At full height, one frozen time alone obeys a monic real polynomial
relation up to a negligible error. The positive infinite time makes
this impossible.
-/

noncomputable section
open AbelFormalization

namespace Short.Descent
open Short.Flat

theorem terminal_height {p h : ℕ} (hh : 0 < h) {x : Hyperreal} (hx : 2 ≤ x)
    (g : RealAnalyticGerm p →+* Hyperreal) (hg : ∀ a, Mod x (g a))
    (hconst : ∀ a : ℝ, g (analyticGermConst 0 a) = Hyperreal.ofReal a)
    (t : Fin h → Hyperreal) (ht : ∀ i, Mod x (t i))
    (hinf : ∀ i c, Hyperreal.ofReal c ≤ t i) :
    height x g t < (p + h : ℕ∞) := by
  let hm := eval_moderate hx g hg t ht
  rw [height_eq x hx g t hm]
  by_contra! hheight
  let i : Fin h := ⟨0, hh⟩
  obtain ⟨f, hf, he⟩ := analyticGerm_polynomial_monic_extraction p h _ hheight i
  let F := (MvPolynomial.eval₂Hom g t).comp (scalarUnivariateEmbedding ℝ (RealAnalyticGerm p) i)
  have hC : ∀ a, F (Polynomial.C a) = Hyperreal.ofReal a := by
    intro a
    have hc : g (algebraMap ℝ (RealAnalyticGerm p) a) = Hyperreal.ofReal a := hconst a
    simpa [F, scalarUnivariateEmbedding] using hc
  have hX : ∀ c : ℝ, Hyperreal.ofReal c ≤ F Polynomial.X := by
    intro c
    simpa [F, scalarUnivariateEmbedding] using hinf i c
  exact monic_hyper_not_negligible F hC hX hf hx he

end Short.Descent
