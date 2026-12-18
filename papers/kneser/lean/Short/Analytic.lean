import Short.AnalyticZero
import Short.AnalyticDerivative
import AbelFormalization.RestrictedRegularZeroInduction

noncomputable section
open AbelFormalization Set
namespace Short
set_option autoImplicit false

theorem analyticFamily_zeroRegular {A : ℝ → ℝ} (hA : AnalyticOnNhd ℝ A (Ioi 0))
    (hbase : ∀ m, RestrictedBaseRegularZeroFiniteForRepresentativeCount A m) :
    IsZeroRegularFunctionFamily (analyticFamily A) := by
  apply AnalyticLift.zero_regular hA
  intro m n g hg
  have hd : restrictedBaseClosedDomain (m := m) (a := n) (AnalyticLift.unitBox m) (1/2 : ℝ) ⊆
      restrictedAbelJetDomain (AnalyticLift.unitBox m) id AnalyticLift.offset := by
    intro y hy
    refine ⟨hy.2, ?_⟩
    intro i
    change 0 < y.1.1 i + 0
    have hi := hy.1 i
    norm_num at hi ⊢
    linarith
  exact hbase m (AnalyticLift.unitBox m) id AnalyticLift.offset (a := n)
    (1/2 : ℝ) hd (fun i z ↦ g z i) hg

end Short
