module

public import PeriodCycles.Realization
public import PeriodCycles.Reduction

@[expose] public section

/-!
# The cost from a compatible semialgebraic triangulation

Count the vertices before barycentric subdivision and
the degrees and numbers of tests for the realization
and form coefficients. The length and coefficients of
transported singular chains are unrestricted.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory CategoryTheory Transport Transport.Flags Chains Volumes Boxes Charts

variable {a b m N A r : ℕ} {X : Type} [TopologicalSpace X] {L : Pairing a X}
  {W : Set (RealSpace a)}

def faceSize (N : ℕ) := 2*(2^N+1)^(N+1)+2*N+1

theorem faceSize_primrec : Primrec faceSize := by
  have hp : Primrec₂ (fun a b : ℕ => a^b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.succ.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (.const _) (hp.comp (Primrec.succ.comp (hp.comp (.const _) .id)) .succ))
    (Primrec.nat_mul.comp (.const _) .id))

theorem faceSize_mono : Monotone faceSize := by
  intro x y h
  unfold faceSize
  gcongr
  exact Nat.le_add_left _ _

theorem faceSize_large (N : ℕ) : 2*N+1 ≤ faceSize N := by unfold faceSize; omega

theorem Triangulation.Realization.Regular.mono {B : Bundle (RealSpace a) X} {T : Triangulation B W}
    {d n : ℕ} {R : T.Realization m d} {Y : Set T.K} {ω : RealSpace (a+m) → Form n m ℂ}
    (h : R.Regular Y ω N) (hN : N ≤ A) : R.Regular Y ω A := by
  refine ⟨h.continuous,fun i => ?_⟩
  obtain ⟨T,hT,hv⟩ := h.coefficients i
  exact ⟨T,hT.mono hN,hv⟩

structure Presentation (L : Pairing a X) (W : Set (RealSpace a)) (N : ℕ) where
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
  computes : chart.ComparisonOn (realization.data top) (realization.data lower)

namespace Presentation

variable (Q : Presentation L W N)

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

def charts : ChainCharts L W (faceSize N) where
  count := Q.chart.count L.dimension
  count_le := Q.count_le
  moments i := Q.moment ((Q.chart.numbering L.dimension).symm i)
  comparison := Q.chart.compare _ _ (fun _ t ht => Q.moment_value _ t ht) Q.computes

end Presentation

def Triangulated : DataClass :=
  fun {_ _ _ N _} Z => ∀ y ∈ Z.domain, ∃ W, Z.covers y W ∧ Nonempty (Presentation Z.pairing W N)

def Branch.resize (Z : Branch b a m N r) (h : N ≤ A) : Branch b a m A r :=
  { Z with dimension := Z.dimension.trans h,subdivision := Z.subdivision.mono h }

theorem Triangulated.price {Z : Branch b a m N r} (h : Triangulated Z)
    {P : ℕ → ℕ} (hp : IntegralBound P) : Z.Price (chainCost P (faceSize N)) := by
  let Y := Z.resize (A := faceSize N) (by have := faceSize_large N; omega)
  have hy : Geometric Y := by
    intro y hy
    obtain ⟨W,hW,⟨Q⟩⟩ := h y hy
    exact ⟨W,hW,⟨Q.charts⟩⟩
  exact hy.price hp

theorem triangulated {P : ℕ → ℕ} (hp : Primrec P) (hm : Monotone P) (hP : IntegralBound P) :
    Conclusion Triangulated (chainCost P ∘ faceSize) := by
  refine conclusion ((chainCost_primrec hp).comp faceSize_primrec) ((chainCost_mono hm).comp faceSize_mono)
    (fun N => ?_) (fun _ _ _ _ _ _ h => h.price hP)
  exact (by have := faceSize_large N; omega : N+1 ≤ faceSize N+1) |>.trans (chainCost_large _ _)

def TriangulatedClaims : Prop :=
  ∀ W, Primrec W → Monotone W → WeightedBound W →
    Conclusion Triangulated (chainCost (integralPrice W) ∘ faceSize)

theorem triangulated_verified : TriangulatedClaims :=
  fun _ hp hm h => triangulated (integralPrice_primrec hp) (integralPrice_mono hm) h.integral

end SharpPeriods.Cycles
