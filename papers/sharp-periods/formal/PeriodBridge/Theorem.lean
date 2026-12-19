module

public import PeriodBridge.Family
public import PeriodVolumes.Rates
public import SharpLN.AnnularRecursion

@[expose] public section

/-!
# Reduction of semialgebraic integrals to logarithmic models

One bounded model family per triple of sizes suffices. The
premise concerns the differential equations on the full
coefficient space. Neither the integrand nor its parameter map
nor a cycle or branch enters the premise.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Bridge

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Set SharpPeriods.Volumes SharpLN.AnnularRecursion Flat.Volume

def LogEstimate (m d l j : ℕ) : Prop :=
  ∃ (D : Sys m d l) (s : Finset (J m d l)) (L : Values m d l)
    (h : Certified D s L), Charts D h.flat j

def LogBound (S : ℕ → ℕ) : Prop :=
  ∀ n m d l, 0 < m → 0 < d → m+d+l ≤ n → ∃ j ≤ S n, LogEstimate m d l j

def envelope (S : ℕ → ℕ) (n : ℕ) := runningMax cost (runningMax S n)

theorem envelope_primrec {S : ℕ → ℕ} (hp : Primrec S) : Primrec (envelope S) :=
  (runningMax_primrec cost_primrec).comp (runningMax_primrec hp)

theorem envelope_mono (S : ℕ → ℕ) : Monotone (envelope S) := by
  have hh (g : ℕ → ℕ) : Monotone (runningMax g) :=
    monotone_nat_of_le_succ fun _ => le_max_right ..
  exact (hh cost).comp (hh S)

theorem LogBound.weighted {S : ℕ → ℕ} (h : LogBound S) : WeightedBound (envelope S) := by
  intro n m hm hn
  let l := labelCount n
  let d := labelDegree l
  have hd : 0 < d := by unfold d labelDegree; positivity
  have hh : m+d+l ≤ requestSize n := by unfold d l requestSize; omega
  obtain ⟨j, hj, D, s, L, hc, ha⟩ := h _ _ _ _ hm hd hh
  have he : cost j ≤ envelope S (requestSize n) :=
    le_runningMax cost (hj.trans (le_runningMax S le_rfl))
  exact ⟨genericSet D.den, generic_dense _ D.nonzero, (chart_cost hc ha).enlarge he he⟩

def RegularReduction : Prop :=
  ∀ S, Primrec S → LogBound S →
    Primrec (integralPrice (envelope S)) ∧ Monotone (integralPrice (envelope S)) ∧
      IntegralBound (integralPrice (envelope S))

theorem regular_reduction : RegularReduction :=
  fun _ hp hs => volume_reduction_verified _ (envelope_primrec hp) (envelope_mono _) hs.weighted

end SharpPeriods.Bridge
