module

public import PeriodBridge.Compact
public import PeriodGeometry.RecursiveCost
public import PeriodVolumes.Region

@[expose] public section

/-!
# Logarithmic charts for the volume system

The ordinary complex system and the sign description of its
admissible real locus are determined by the flat equations.
The remaining datum is a family of compact algebraic logarithmic
charts for this particular system.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Bridge

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Set MvPolynomial SharpPeriods.AlgebraicChart SharpPeriods.Horizontal SharpPeriods.Volumes

open Flat.Volume

variable {n m d l b : ℕ}

def coordinates (n : ℕ) : Fin n → AlgebraicChart.Fraction n := fun i => ⟨X i, 1⟩

theorem coordinates_map : baseMap (coordinates n) = liftReal := by
  funext x i
  change eval (liftReal x) (X i) / eval (liftReal x) 1 = liftReal x i
  simp

theorem region_eq (D : Sys m d l) : Volumes.region D.den = interior D := by
  ext x
  simp only [Volumes.region, genericSet, Flat.Volume.interior, Flat.Data.regular, mem_preimage, mem_inter_iff,
    mem_ofPred_eq, encode_decode]

def signBound (D : Sys m d l) : ℕ :=
  SharpLN.Delineation.price (arity m d l+m) (regionDegree d l D.den.totalDegree)

def source (D : Sys m d l) (b : ℕ) :
    AlgebraicChart.Input (arity m d l) (arity m d l) (signBound D) (b+1) where
  source := interior D
  map := coordinates _
  regular _ _ _ := by simp [coordinates, AlgebraicChart.Fraction.regular]
  degrees _ := by simp [coordinates]
  signs := by rw [← region_eq]; exact region_budget D.den

def Charts (D : Sys m d l) (hf : D.ZeroCurvature) (j : ℕ) : Prop :=
  l+1+finalSize m d l ≤ j ∧
    ∃ b t, ∃ A : AlgebraicChart.Family (ordinary D hf) (source D b) t, A.Scale j

theorem exists_charts {D : Sys m d l} {hf : D.ZeroCurvature} {t : ℕ}
    (A : AlgebraicChart.Family (ordinary D hf) (source D b) t) : ∃ j, Charts D hf j := by
  obtain ⟨j, hj, hA⟩ := A.scale_exists (l+1+finalSize m d l)
  exact ⟨j, hj, b, t, A, hA⟩

def cost (j : ℕ) := AlgebraicChart.Family.formatCap j + AlgebraicChart.Family.degreeCap j + j + 2

theorem cost_primrec : Primrec cost :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp AlgebraicChart.Family.format_primrec
      AlgebraicChart.Family.degree_primrec) .id) (.const 2)

theorem chart_cost {D : Sys m d l} {s : Finset (J m d l)} {L : Values m d l}
    (h : Certified D s L) {j : ℕ} (ha : Charts D h.flat j) :
    Psi _ (weightedGraph (genericSet D.den)) (cost j) (cost j) := by
  obtain ⟨hj, b, t, A, hA⟩ := ha
  have hb : D.den.totalDegree ≤ l+1+finalSize m d l :=
    h.degree.1.trans (Nat.le_add_left _ _)
  have hg := horizontal h.solution h.opens h.flat
  have hy : (ordinary D h.flat).RealSolution (source D b).source (baseMap (source D b).map)
      (raised (Flat.cut s moments)) := by
    change (ordinary D h.flat).RealSolution (interior D) (baseMap (coordinates _)) _
    rwa [coordinates_map]
  have he := A.uniform_cost hA (show 1 ≤ j by omega) hj (pair hb h.outputs)
    (pair_regular hb h.outputs h.solution.valid) hy
  have hc := scalar_cost hb h.outputs (w := weight m d l) h.identity h.solution.valid he
  change Psi _ (Volumes.graph (Volumes.region D.den) (weight m d l)) _ _
  rw [region_eq]
  have hn : arity m d l ≤ j := hA.ambient
  exact hc.enlarge (by unfold cost; omega) (by unfold cost; omega)

end SharpPeriods.Bridge
