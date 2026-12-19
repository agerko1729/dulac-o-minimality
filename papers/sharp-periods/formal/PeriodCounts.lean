module

public import PeriodCounts.Configuration

@[expose] public section

/-!
# Quantitative comparison of the logarithmic families and period costs
-/

namespace SharpPeriods.Counts

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

open Volumes Boxes Height Horizontal Flat.Volume

structure Claims : Prop where
  families : ∀ {s t : ℕ}, 1000 ≤ s → t ≤ s → Within s 68 (AlgebraicChart.Family.formatCap t) ∧
    Within s 68 (AlgebraicChart.Family.degreeCap t)
  charts : ∀ {N m d l : ℕ}, 0 < d → m ≤ N → d ≤ N → l ≤ N →
    arity m d l ≤ Height.price N ∧ rank m d l ≤ Height.price N ∧
    ∃ (D : Sys m d l) (u : Finset (J m d l)) (L : Values m d l) (h : GKZ.Certificate D u L),
      Height.Bounded N _ D.den ∧ (∀ i j q, Height.Bounded N _ (D.num i j q)) ∧
      (∀ i, Height.Bounded N _ (L i)) ∧ Nonempty (Principal.NilModel (Nil.den D) (Nil.num D)) ∧
      Configuration (Bridge.ordinary D h.laws.flat) (upper 100 N)
  volume : ∀ {k n m d l : ℕ}, ScaleBound k → 0 < m → 0 < d → m+d+l ≤ n →
    Psi (arity m d l+1) (weightedGraph (Set.univ : Set (Arrangement m d l)))
      (upper (k+106) n) (upper (k+106) n)
  graphs : ∀ {k : ℕ}, ScaleBound k → IntegralBound (upper (k+133))
  periods : ∀ {k : ℕ}, ScaleBound k → k+133 ≤ 2^20 → IntegralBound periodFormat

theorem verified : Claims where
  families hs ht := ⟨family_format hs ht,family_degree hs ht⟩
  charts := volume_configuration
  volume h hm hd hn := model_full (model_bound h) hm hd hn
  graphs := scale_integral
  periods := scale_period

end
end SharpPeriods.Counts
