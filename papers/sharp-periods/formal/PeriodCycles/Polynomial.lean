module

public import PeriodCycles.Parameters
public import PeriodCycles.Branch

@[expose] public section

/-!
# Transported parameter-polynomial periods

There is no charge for the number of simplex terms, the
homology rank, or the semialgebraic complexity inside a
fiber. A uniform bound for the weighted slot degree
suffices. This result has no weighted-volume hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Boxes

namespace Polynomial

variable {a b m N r : ℕ} {W : Set (RealSpace a)} {ι : Type*} [Fintype ι]

theorem combination {g : ι → RealSpace a → ℂ}
    (h : ∀ i s, On W (fun t => coord s (g i t)) N)
    (w : ι → ℂ) (L : ℂ →L[ℝ] ℝ) : On W (fun t => L (∑ i, w i * g i t)) N := by
  simp only [map_sum]
  refine On.sum fun i => ?_
  have hh := On.sum (fun s => (h i s).scale (L (w i * axis s)))
  exact hh.congr fun t _ => (scalar_mul L (w i) (g i t)).symm

structure Term (W : Set (RealSpace a)) (N : ℕ) where
  dim : ℕ
  ambient : ℕ
  mapDegree : ℕ
  formDegree : ℕ
  chart : Chart W dim ambient mapDegree formDegree
  bound : dim*mapDegree+formDegree ≤ N

def Term.value (T : Term W N) := T.chart.value

theorem Term.degree (T : Term W N) (s : Fin 2) : On W (fun t => coord s (T.value t)) N :=
  (T.chart.degree s).mono T.bound

/-- Arbitrarily many charts are permitted. -/
def Geometric : DataClass :=
  fun {_ _ _ N _} Z => ∀ y ∈ Z.domain, ∃ W, Z.covers y W ∧
    ∃ (q : ℕ) (G : Fin q → Term W N), Nonempty (Comparison Z.pairing W (fun i => (G i).value))

def format (N : ℕ) := max (N+1) (2*N)

theorem format_primrec : Primrec format :=
  Primrec.nat_max.comp .succ (Primrec.nat_mul.comp (.const _) .id)

theorem format_mono : Monotone format := by intro x y h; unfold format; omega

theorem Geometric.price {Z : Branch b a m N r} (h : Geometric Z) : Z.Price (format N) := by
  apply Z.price (le_max_left _ _)
  intro y hy
  obtain ⟨W,hW,q,G,hG⟩ := h y hy
  refine ⟨W,hW,q,fun i => (G i).value,hG,fun w => ?_⟩
  have hd := Z.dimension
  have hm := Z.coordinates
  have hg := On.graph (fun i => combination (fun j s => (G j).degree s) w (Z.out i)) (by omega)
  exact hg.enlarge (by omega) (le_max_right _ _)

/-- An unconditional sharp filtration for the indicated
geometric presentations in all homological degrees. -/
def Claims : Prop := Conclusion Geometric format

theorem polynomial_cycles_verified : Claims :=
  conclusion format_primrec format_mono (fun _ => le_max_left _ _) (fun _ _ _ _ _ _ h => h.price)

end Polynomial

end SharpPeriods.Cycles
