module

public import PeriodGeometry.AxisPlace
public import PeriodGeometry.ChartFlat
public import PeriodGeometry.FreeLattice

@[expose] public section

/-!
# The differential module at a marked axis

The transverse Euler operator acts trivially on
coefficient residues. All chart derivatives preserve
the prime and the constant field. Thus a tame
transverse lattice extends to a common one.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix SharpLN.LN SharpPeriods.Lattice SharpPeriods.HolomorphicGerm

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a r : ℕ} {A : Affine n a} (D : A.Disc) (i : Fin n)

theorem normalized_prime : Prime (D.normalized i) :=
  (Ideal.span_singleton_prime (D.params.nonzero i)).mp (D.params.prime i)

theorem resolve_place (p : Ideal D.Ring) [p.IsPrime] (hp : p.height = 1) (hx : D.marked i ∈ p) :
    (D.order i).val < D.s ∧ p = D.prime (D.order i) := by
  have hi : A.u D.center i = 0 := by
    by_contra h
    have hu : IsUnit (D.marked i) := (local_unit D.germ_analytic _).mpr (by rwa [D.mark_value])
    exact Ideal.IsPrime.ne_top' (p.eq_top_of_isUnit_mem hx hu)
  have he := hx
  rw [D.marked_rule,hi,map_zero,zero_add] at he
  have hu : D.num (D.ρ : ℂ) ∉ p := fun ht => Ideal.IsPrime.ne_top' (p.eq_top_of_isUnit_mem ht D.scale_unit)
  have hm := (Ideal.IsPrime.mem_or_mem ‹p.IsPrime› he).resolve_left hu
  exact ⟨(D.first i).mpr hi,Ideal.eq_span_singleton_of_height_eq_one hp hm (D.normalized_prime _)⟩

def baseMap := algebraMap D.Ring (D.At i)

def incl := algebraMap (D.At i) D.Field

def axisScalar := (D.baseMap i).comp D.num

def axisRat := (D.axisScalar i).comp (Rat.castHom ℂ)

theorem tower (t : D.Ring) : D.incl i (D.baseMap i t) = D.mapRing t :=
  (IsScalarTower.algebraMap_apply _ _ _ _).symm

theorem scalar_tower (x : ℂ) : D.incl i (D.axisScalar i x) = D.embed x := D.tower i _

theorem rat_tower (x : ℚ) : D.incl i (D.axisRat i x) = D.embed (x:ℂ) := D.scalar_tower i _

theorem axis_regular : D.calculus.Regular (D.At i) := D.calculus.regular_local D.regular_ring _

def axisDiff := D.calculus.base (D.axis_regular i)

theorem axisDiff_base (j : Fin n) (t : D.Ring) :
    D.axisDiff i j (D.baseMap i t) = D.baseMap i (D.δ j t) := by
  apply IsFractionRing.injective (D.At i) D.Field
  rw [axisDiff,D.calculus.base_eq]
  change D.calculus.diff j (D.incl i (D.baseMap i t)) = D.incl i (D.baseMap i (D.δ j t))
  rw [tower,tower]
  exact (D.calculus.base_eq ..).symm

theorem axisDiff_rat (j : Fin n) (x : ℚ) : D.axisDiff i j (D.axisRat i x) = 0 := by
  change D.axisDiff i j (D.baseMap i (D.num (x:ℂ))) = _
  rw [axisDiff_base,δ_num,map_zero]

theorem axisDiff_generator (j : Fin n) (hi : i.val < D.s) :
    D.axisDiff i j (D.generator i) = if j = D.order.symm i then D.generator i else 0 := by
  change D.axisDiff i j (D.baseMap i (D.normalized i)) = _
  rw [axisDiff_base]
  by_cases hj : j = D.order.symm i
  · subst j
    have he : D.δ (D.order.symm i) (D.normalized i) = D.normalized i := by
      apply IsFractionRing.injective D.Ring D.Field
      rw [δ,D.calculus.base_eq]
      exact D.derivative_parameter i hi
    rw [he,ite_eq_left rfl]; rfl
  have hj' : D.order j ≠ i := fun h => hj (D.order.eq_symm_apply.mpr h)
  rw [ite_eq_right hj,derive]
  change D.baseMap i (_ * (D.params.diff (D.order j)).op (D.params.param i)) = _
  rw [D.params.transverse,ite_eq_right hj',mul_zero,map_zero]

theorem axisDiff_transverse (hi : i.val < D.s) (x : D.At i) :
    D.generator i ∣ D.axisDiff i (D.order.symm i) x := by
  obtain ⟨y,hy⟩ := D.transverse_regular i hi _ (InRing.map x)
  refine ⟨y,?_⟩
  apply IsFractionRing.injective (D.At i) D.Field
  rw [map_mul,← D.parameter_eq,hy,mul_div_cancel₀ _ (D.parameter_ne i),axisDiff,D.calculus.base_eq]

variable (V : D.Actions r)

abbrev axisOps := D.calculus.rowOps V (D.axis_regular i)

def axisEuler (hi : i.val < D.s) : EulerOp (D.At i) (Row D.Field r) where
  constants := D.axisRat i
  op := (D.axisOps i V).op (D.order.symm i)
  t := D.generator i
  linear a x := by
    rw [Operators.leibniz]
    change D.axisDiff i _ _ • _ + _ = _
    rw [D.axisDiff_rat,zero_smul,zero_add]
  shift x := by
    rw [Operators.leibniz]
    change D.axisDiff i _ _ • _ + _ = _
    rw [D.axisDiff_generator i _ hi,ite_eq_left rfl]

theorem compatible (hi : i.val < D.s) (h : D.calculus.CommutingRows V) :
    (D.axisEuler i V hi).Compatible (D.axisOps i V) (D.order.symm i) := by
  refine ⟨rfl,D.axisDiff_transverse i hi,?_,D.axisDiff_rat i,h _⟩
  intro k
  change D.generator i ∣ D.axisDiff i k (D.generator i)
  rw [D.axisDiff_generator i k hi]
  split <;> simp

/-- Regular singularity with rational exponents for one
Euler direction. Only this direction need preserve the
lattice. -/
def Tame (hi : i.val < D.s) : Prop :=
  ∃ (N : Submodule (D.At i) (Row D.Field r)) (q : List ℚ),
    N.FG ∧ Submodule.span D.Field (N : Set (Row D.Field r)) = ⊤ ∧ (D.axisEuler i V hi).Tame N q

theorem tame_framing (hi : i.val < D.s) (h : D.calculus.CommutingRows V) (ht : D.Tame i V hi) :
    ∃ q, Nonempty (Framing (D.axisOps i V) (D.generator i) (D.axisRat i) (D.order.symm i) q) := by
  obtain ⟨N,q,hN,hs,hT⟩ := ht
  exact ⟨q,(D.compatible i V hi h).framing (D.uniformizer i) hs hN hT⟩

end SharpPeriods.AlgebraicChart.Affine.Disc