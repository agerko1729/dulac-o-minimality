module

public import PeriodCycles.Realization
public import PeriodCycles.Polynomial

@[expose] public section

/-!
# Parameter-polynomial realizations

No bound is imposed on the number of vertices or the
complexity of a semialgebraic realization. Polynomial
dependence on the slots suffices, including fixed
semialgebraic shapes translated by polynomial maps.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory CategoryTheory Transport Transport.Flags Chains Volumes Boxes Charts

namespace Polynomial

variable {a n m d e N D : ℕ} {X : Type} [TopologicalSpace X]
  {B : Bundle (RealSpace a) X} {W : Set (RealSpace a)} {T : Triangulation B W}

structure Dependence (R : T.Realization m D) (Y : Set T.K) (ω : RealSpace (a+m) → Form n m ℂ)
    (d e : ℕ) : Prop where
  continuous : ∀ t ht, ContinuousOn (fun y => ω (Fin.append t y)) (R.image Y t ht)
  map : ∀ x ∈ unionFaces T.domain, ∀ j, On W (fun t => R.map (Fin.append t x) j) d
  form : ∀ x : T.K, x ∈ Y → ∀ (I : Fin n → Fin m) s,
    On W (fun t => coord s (ω (Fin.append t (R.map (Fin.append t (blend x.val)))) (frame m ∘ I))) e

namespace Dependence

variable {R : T.Realization m D} {Y : Set T.K} {ω : RealSpace (a+m) → Form n m ℂ}
  (h : Dependence R Y ω d e)

def chart (σ : pieces T.K n) (hσ : σ.val ∈ within Y n) : Chart W n m d e where
  sigma := Jet.slice (sliceMap (entry σ) R.map)
  omega t y := ω (Fin.append t y)
  semialgebraic t ht := ⟨_,Tests.specialize
    (graph_slice (entry_poly σ) (fun _ hx => R.contains (entry_mem σ hx)) R.graph) ht⟩
  continuous t ht := by
    apply (sample_continuous ((R.toAmbient t ht).comp σ.val)).congr
    intro x hx
    rw [slice_apply,sample,asDelta_mem hx,ContinuousMap.comp_apply]
    exact (R.at_simplex σ t ht ⟨x,hx⟩).symm
  regular t ht := (h.continuous t ht).mono (R.coordinates_mem σ hσ t ht)
  mapDegree x hx j := by
    simp only [slice_apply]
    exact h.map _ (entry_mem σ hx) j
  formDegree x hx I s := by
    simp only [slice_apply,entry_eq σ ⟨x,hx⟩]
    exact h.form _ (hσ _) I s

def term (σ : pieces T.K n) (hσ : σ.val ∈ within Y n) (hb : n*d+e ≤ N) : Term W N :=
  ⟨n,m,d,e,h.chart σ hσ,hb⟩

theorem term_value (σ : pieces T.K n) (hσ : σ.val ∈ within Y n) (hb : n*d+e ≤ N)
    {t : RealSpace a} (ht : t ∈ W) :
    (h.term σ hσ hb).value t = R.data ω t σ.val :=
  (R.data_eq ω σ t ht).symm

end Dependence

variable {L : Pairing a X}

structure Parametric (L : Pairing a X) (W : Set (RealSpace a)) (N : ℕ) where
  chart : Triangulation L.bundle W
  ambient : ℕ
  budget : ℕ
  realization : chart.Realization ambient budget
  top : RealSpace (a+ambient) → Form L.dimension ambient ℂ
  lower : RealSpace (a+ambient) → Form L.dimension.pred ambient ℂ
  mapDegree : ℕ
  formDegree : ℕ
  bound : L.dimension*mapDegree+formDegree ≤ N
  regular : Dependence realization univ top mapDegree formDegree
  relative : L.dimension ≠ 0 → Dependence realization (part chart.K chart.Z) lower mapDegree formDegree
  computes : chart.ComparisonOn (realization.data top) (realization.data lower)

namespace Parametric

variable (Q : Parametric L W N)

def term : Q.chart.index L.dimension → Term W N :=
  Sum.elim (fun σ => Q.regular.term σ (fun _ => mem_univ _) Q.bound)
    (fun σ => (Q.relative σ.property.2.2).term (lowerInclusion _ _ _ σ) σ.property.2.1
      ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pred_le _)) _).trans Q.bound))

theorem term_value (i : Q.chart.index L.dimension) (t : RealSpace a) (ht : t ∈ W) :
    (Q.term i).value t = selections Q.chart.K Q.chart.Z L.dimension
      (Q.realization.data Q.top t) (Q.realization.data Q.lower t) i := by
  rcases i with σ | σ
  · exact Q.regular.term_value σ _ _ ht
  · exact (Q.relative σ.property.2.2).term_value (lowerInclusion _ _ _ σ) _ _ ht

end Parametric

def Triangulated : DataClass :=
  fun {_ _ _ N _} Z => ∀ y ∈ Z.domain, ∃ W, Z.covers y W ∧ Nonempty (Parametric Z.pairing W N)

theorem Triangulated.geometric {b r : ℕ} {Z : Branch b a m N r} (h : Triangulated Z) : Geometric Z := by
  intro y hy
  obtain ⟨W,hW,⟨Q⟩⟩ := h y hy
  let G i := Q.term ((Q.chart.numbering Z.pairing.dimension).symm i)
  exact ⟨W,hW,_,G,⟨Q.chart.compare _ _ (fun _ t ht => Q.term_value _ t ht) Q.computes⟩⟩

def TriangulatedClaims : Prop := Conclusion Triangulated format

theorem triangulated_verified : TriangulatedClaims :=
  conclusion format_primrec format_mono (fun _ => le_max_left _ _) (fun _ _ _ _ _ _ h => h.geometric.price)

end Polynomial

end SharpPeriods.Cycles
