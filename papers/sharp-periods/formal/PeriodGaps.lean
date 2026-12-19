module

public import PeriodGaps.Cost

@[expose] public section

/-!
# Projective alterations with a fixed number of hierarchy iterations
-/

namespace SharpPeriods.Alteration.Gaps

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

open Probe Circuit Clusters

/-- The gap construction gives a bound on each projection polynomial,
on the common ramification and on the final affine and projective
charts. -/
structure Claims : Prop where
  project : ∀ {n d D} (P : Source n d D), ∃ E : Equation P, E.A ≠ 0 ∧ E.A.totalDegree ≤ cap d D
  roots : ∀ {n d D m N k H} {P : Source n d D} (E : Equation P)
    {β : Space m → Space n} {o : Space m} {C : Palette},
    Regular β 0 → Marked o k (fun x => pol E.A (β x)) →
    Point C H o (fun x => P.family (β x)) → Rich C N → m ≤ N →
    d ≤ N → multiplier d ≤ N → k*multiplier d ≤ N →
    ∃ z : Space m → Space d, Point C (budget N H) o z ∧
      (∀ᶠ x in 𝓝 0, form (P.family (β (ram o (multiplier d) x))) = Probe.factors (z x)) ∧
        ∀ i j, Null (fun x => z x i - z x j) 0 ∨ Marked o (k*multiplier d) (fun x => z x i - z x j)
  affine : ∀ {s n : ℕ} {P : Boxes.CPoly n}, P ≠ 0 → 32 ≤ s → n ≤ s → P.totalDegree ≤ s →
    ∃ t : Finset (Chart (pol P)), t.card ≤ levelZero^[50] s ∧
      (∀ A ∈ t, A.Small (levelZero^[50] s) ∧ A.Maximal) ∧ CompactLifting t
  projective : ∀ {s n : ℕ} {P : Boxes.CPoly n}, P ≠ 0 → 32 ≤ s → n ≤ s → P.totalDegree ≤ s →
    ∃ A : Projective.Atlas P, AtlasBound A (levelZero^[53] s)

theorem verified : Claims where
  project P := by obtain ⟨E⟩ := equation P; exact ⟨E,E.nonzero,E.degree⟩
  roots := labeled
  affine hP hs hn hd := by
    obtain ⟨t,ht,hh,hc⟩ := effective_lifting hP hd
    have he := Cost.chart_bound hs hn le_rfl
    exact ⟨t,ht.trans he,fun A hA => ⟨(hh A hA).1.mono he,(hh A hA).2.2⟩,hc⟩
  projective := bounded_atlas

end
end SharpPeriods.Alteration.Gaps
