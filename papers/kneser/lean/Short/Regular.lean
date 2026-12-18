import Short.SeparatedRank
import Short.LogScalePair
import AbelFormalization.RestrictedBaseZeroCase
import AbelFormalization.RestrictedAllRepresentativesDiverge

/-! The outer induction for the ordinary exponential. An infinite regular
zero set would give a separated system of too high rank. -/

noncomputable section
namespace Short
open AbelFormalization Filter

theorem regular_step {A : ℝ → ℝ} (hA : IsAbel A) {m : ℕ}
    (hl : RestrictedBaseRegularZeroFiniteForRepresentativeCount A m) :
    RestrictedBaseRegularZeroFiniteForRepresentativeCount A (m+1) := by
  intro ι _ p D rep off a R hD F hF
  by_contra hinf
  obtain ⟨x,w,hxi,hxm,hw,hwl,hxs⟩ :=
    hA.exists_restrictedRegularZeroSequence_all_representatives_tendsto hl D rep off R hD F hF hinf
  exact separated_rank hA D rep off R F hF x hxm hxs w hw hwl
    (LogScale_pair_negl hA hl D rep off R hD F hF x w hxi hxm hw hwl hxs)

theorem regular_zeros {A : ℝ → ℝ} (hA : IsAbel A) (m : ℕ) :
    RestrictedBaseRegularZeroFiniteForRepresentativeCount A m := by
  induction m with
  | zero => exact hA.restrictedBaseRegularZeroFiniteForRepresentativeCount_zero
  | succ m ih => exact regular_step hA ih

end Short
