module

public import PeriodCycles.Minors

@[expose] public section

/-!
# First derivatives in real coordinates

The derivative test uses an arbitrary upper bound on the
supremum norm of the displacement. This gives polynomial
inequalities even in dimension zero.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Filter Asymptotics
open scoped Topology

namespace Jet

variable {n m : ℕ}

abbrev Code (n m : ℕ) := RealSpace (n*m)

def entry (a : Code n m) (i : Fin n) (j : Fin m) := a (finProdFinEquiv (i,j))

def encode (A : RealSpace n →L[ℝ] RealSpace m) : Code n m :=
  fun i => columns A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

@[simp] theorem entry_encode (A : RealSpace n →L[ℝ] RealSpace m) (i : Fin n) (j : Fin m) :
    entry (encode A) i j = columns A i j := by simp [entry,encode]

def decode (a : Code n m) : RealSpace n →L[ℝ] RealSpace m :=
  LinearMap.toContinuousLinearMap ((Pi.basisFun ℝ (Fin n)).constr ℝ (entry a))

@[simp] theorem columns_decode (a : Code n m) (i : Fin n) : columns (decode a) i = entry a i :=
  (Pi.basisFun ℝ (Fin n)).constr_basis ℝ _ _

@[simp] theorem encode_decode (a : Code n m) : encode (decode a) = a := by
  funext i
  simp only [encode,columns_decode,entry,Prod.mk.eta,Equiv.apply_symm_apply]

@[simp] theorem decode_encode (A : RealSpace n →L[ℝ] RealSpace m) : decode (encode A) = A := by
  apply ContinuousLinearMap.coe_injective
  apply (Pi.basisFun ℝ (Fin n)).ext
  intro i
  change columns (decode (encode A)) i = columns A i
  ext j
  simp

@[simp] theorem encode_zero : encode (0 : RealSpace n →L[ℝ] RealSpace m) = 0 := by ext; simp [encode,columns]

def act (a : Code n m) (x : RealSpace n) (j : Fin m) := ∑ i, x i * entry a i j

theorem decode_apply (a : Code n m) (x : RealSpace n) : decode a x = act a x := by
  have he : x = ∑ i, x i • frame n i := by
    simpa only [frame,Pi.basisFun_repr] using ((Pi.basisFun ℝ (Fin n)).sum_repr x).symm
  have ha (i : Fin n) : decode a (frame n i) = entry a i := columns_decode a i
  conv_lhs => rw [he,map_sum]
  ext j
  simp only [map_smul,ha,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,act]

def test (x y : RealSpace n) (v w : RealSpace m) (a : Code n m) (ε δ r : ℝ) : Prop :=
  0 ≤ r ∧ r < δ ∧ (∀ i, |y i - x i| ≤ r) →
    ∀ j, |w j - v j - act a (y-x) j| ≤ ε*r

def valid (f : RealSpace n → RealSpace m) (x : RealSpace n) (a : Code n m) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y r, test x y (f x) (f y) a ε δ r

theorem valid_iff (f : RealSpace n → RealSpace m) (x : RealSpace n) (a : Code n m) :
    valid f x a ↔ HasFDerivAt f (decode a) x := by
  rw [hasFDerivAt_iff_isLittleO,isLittleO_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ,hδ,ht⟩ := h ε hε
    refine Metric.eventually_nhds_iff.mpr ⟨δ,hδ,fun y hy => ?_⟩
    rw [dist_eq_norm] at hy
    rw [decode_apply,pi_norm_le_iff_of_nonneg (mul_nonneg hε.le (norm_nonneg _))]
    have hh := ht y ‖y-x‖ ⟨norm_nonneg _,hy,fun i => norm_le_pi_norm (y-x) i⟩
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using hh
  · intro h ε hε
    obtain ⟨δ,hδ,ht⟩ := Metric.eventually_nhds_iff.mp (h hε)
    refine ⟨δ,hδ,?_⟩
    rintro y r ⟨hr,hrδ,hy⟩
    have hd : ‖y-x‖ ≤ r := (pi_norm_le_iff_of_nonneg hr).mpr hy
    have hv := ht (show dist y x < δ by rw [dist_eq_norm]; exact hd.trans_lt hrδ)
    have hw := (pi_norm_le_iff_of_nonneg (mul_nonneg hε.le hr)).mp
      (hv.trans (mul_le_mul_of_nonneg_left hd hε.le))
    simpa only [decode_apply,Pi.sub_apply,Real.norm_eq_abs] using hw

/-- Where no derivative exists, Mathlib chooses the zero map. -/
theorem derivative_iff (f : RealSpace n → RealSpace m) (x : RealSpace n) (a : Code n m) :
    a = encode (fderiv ℝ f x) ↔ valid f x a ∨ (a = 0 ∧ ¬∃ b, valid f x b) := by
  have h : (∃ b, valid f x b) ↔ DifferentiableAt ℝ f x := by
    constructor
    · rintro ⟨b,hb⟩; exact ((valid_iff ..).mp hb).differentiableAt
    · intro hd
      refine ⟨encode (fderiv ℝ f x),(valid_iff ..).mpr ?_⟩
      simpa only [decode_encode] using hd.hasFDerivAt
  rw [h,valid_iff]
  by_cases hd : DifferentiableAt ℝ f x
  · simp only [hd,not_true_eq_false,and_false,or_false]
    constructor
    · rintro rfl
      simpa only [decode_encode] using hd.hasFDerivAt
    · intro he
      rw [he.fderiv,encode_decode]
  · have hn : ¬ HasFDerivAt f (decode a) x := fun hh => hd hh.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hd,encode_zero]
    simp only [hd,hn,not_false_eq_true,and_true,false_or]

end Jet


end SharpPeriods.Cycles
