module

public import PeriodForms.Compare

@[expose] public section

/-!
# Integration with identities required only where the branch is used
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Forms

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set CategoryTheory Transport Transport.Flags Chains Volumes

variable {a b m N r : ℕ} {X : Type} [TopologicalSpace X] {L : Pairing a X}
  {W U : Set (RealSpace a)}

structure Shape (L : Pairing a X) (W : Set (RealSpace a)) (N : ℕ) where
  chart : Triangulation L.bundle W
  vertices : chart.vertices ≤ N
  dimension : L.dimension ≤ N
  ambient : ℕ
  ambient_le : ambient ≤ N
  realization : chart.Realization ambient N
  top : RealSpace (a+ambient) → Form L.dimension ambient ℂ
  lower : RealSpace (a+ambient) → Form L.dimension.pred ambient ℂ
  regular : realization.Regular univ top N
  relative : L.dimension ≠ 0 → realization.Regular (part chart.K chart.Z) lower N

namespace Shape

variable (Q : Shape L W N)

theorem count_le : Q.chart.count L.dimension ≤ faceSize N := by
  have hv := Q.vertices
  have hn := Q.dimension
  have h : 2*(2^Q.chart.vertices+1)^(L.dimension+1) ≤ 2*(2^N+1)^(N+1) := by
    gcongr
    exact Nat.le_add_left _ _
  exact (Q.chart.count_le _).trans (h.trans (by unfold faceSize; omega))

def moment : Q.chart.index L.dimension → Moment W (faceSize N) := by
  have h := faceSize_large N
  have hn := Q.dimension
  have hm := Q.ambient_le
  have hp := Nat.pred_le L.dimension
  refine Sum.elim (fun σ => ?_) (fun σ => ?_)
  · exact Q.realization.moment (Q.regular.mono (by omega)) σ (fun _ => mem_univ _) (by omega) (by omega)
  · exact Q.realization.moment ((Q.relative σ.property.2.2).mono (by omega))
      (lowerInclusion _ _ _ σ) σ.property.2.1 (by omega) (by omega)

theorem moment_value (i : Q.chart.index L.dimension) (t : RealSpace a) (ht : t ∈ W) :
    (Q.moment i).value t = selections Q.chart.K Q.chart.Z L.dimension
      (Q.realization.data Q.top t) (Q.realization.data Q.lower t) i := by
  rcases i with σ | σ
  · exact (Q.realization.data_eq Q.top σ t ht).symm
  · exact (Q.realization.data_eq Q.lower (lowerInclusion _ _ _ σ) t ht).symm

def moments (i : Fin (Q.chart.count L.dimension)) :=
  Q.moment ((Q.chart.numbering L.dimension).symm i)

def Evaluated (U : Set (RealSpace a)) : Prop :=
  ∀ t (ht : t ∈ W), t ∈ U → Q.chart.Integrates t ht
    (Q.realization.data Q.top t) (Q.realization.data Q.lower t) (L.value t)

def comparison (h : Q.Evaluated U) :
    Comparison L (W ∩ U) (fun i => (Q.moments i).value) :=
  compare Q.chart _ _ (fun _ t ht => Q.moment_value _ t ht) inter_subset_left
    (fun t ht => h t ht.1 ht.2)

end Shape

theorem price {Z : Branch b a m N r} (U : Set (RealSpace a))
    (hv : ∀ z ∈ Z.domain, suffix z ∈ U)
    (h : ∀ y ∈ Z.domain, ∃ W, Z.covers y W ∧ ∃ Q : Shape Z.pairing W N, Q.Evaluated U)
    {P : ℕ → ℕ} (hp : IntegralBound P) : Z.Price (chainCost P (faceSize N)) := by
  let d := faceSize N
  have hd : N ≤ d := by have := faceSize_large N; omega
  apply Z.price ((Nat.add_le_add_right hd 1).trans (chainCost_large _ _))
  intro y hy
  obtain ⟨W,hW,Q,hQ⟩ := h y hy
  refine ⟨W ∩ U,fun z hz => ⟨hW z hz,hv z hz.1⟩,_,_,⟨Q.comparison hQ⟩,fun w => ?_⟩
  have hx := Z.dimension
  have hm := Z.coordinates
  have ht : Q.chart.count Z.pairing.dimension ≤ d := Q.count_le
  have hg := moment_cost Q.moments w Z.out (by omega) hp
  rw [Fintype.card_fin] at hg
  have hg' : GraphOn W (fun t i => Z.out i (∑ j, w j * (Q.moments j).value t))
      (chainCost P d-b) (chainCost P d) := by
    refine hg.enlarge ?_ ?_
    · apply Nat.le_sub_of_add_le
      unfold chainCost d at *
      nlinarith
    · have hh := Nat.mul_le_mul_right (simplexCost P d+2) (by omega : Q.chart.count Z.pairing.dimension*2 ≤ 2*d)
      unfold chainCost d at *
      nlinarith
  obtain ⟨E,hE,hv'⟩ := hg'
  exact ⟨E,hE,fun t ht => hv' t ht.1⟩

end SharpPeriods.Forms
