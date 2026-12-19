module

public import PeriodSphere.Wedge

@[expose] public section

/-!
# The exterior derivative on complex tangent spaces
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

variable {n m : ℕ}

def enlist (b : CSpace m →L[ℂ] ℂ) (A : CSpace m →L[ℂ] CSpace n) : CSpace m →ₗ[ℂ] CSpace (n+1) where
  toFun x := Fin.cons (b x) (A x)
  map_add' x y := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c x := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : CSpace m → ℂ} {x : E}
  (D : E →L[ℝ] CSpace m)

/-- Expand the determinant along its derivative column. -/
theorem exterior_eq (h : DifferentiableAt ℂ c (D x)) (A : CSpace m →L[ℂ] CSpace n) (v : Fin (n+1) → E) :
    extDeriv (form D c A) x v =
      (Matrix.of (fun i => enlist (fderiv ℂ c (D x)) A (D (v i)))).det := by
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [form_derivative D h A]
  simp only [ContinuousAlternatingMap.smul_apply,wedge_eq,smul_eq_mul]
  let b := fderiv ℂ c (D x)
  have he : (Matrix.of (fun i => enlist b A (D (v i)))).submatrix i.succAbove Fin.succ =
      Matrix.of (fun j k => A (D (i.removeNth v j)) k) := by
    ext j k
    simp [enlist,Fin.removeNth]
  rw [he]
  simp [enlist,mul_assoc]

theorem exterior_zero (h : DifferentiableAt ℂ c (D x)) (A : CSpace m →L[ℂ] CSpace n) (v : Fin (n+1) → E)
    (hv : ¬ LinearIndependent ℂ (D ∘ v)) : extDeriv (form D c A) x v = 0 := by
  rw [exterior_eq D h A]
  exact Matrix.det_eq_zero_of_not_linearIndependent_rows
    (fun hi => hv (LinearIndependent.of_comp (enlist (fderiv ℂ c (D x)) A) hi))

/-- More tangent vectors than the dimension of any smooth
complete intersection are dependent over the complex numbers. -/
theorem tangent_dependent {r : ℕ} (p : CSpace m →ₗ[ℂ] CSpace r) (h : Function.Surjective p)
    (hd : m ≤ n+r) {v : Fin (n+1) → CSpace m} (hv : ∀ i, p (v i) = 0) : ¬ LinearIndependent ℂ v := by
  intro hi
  have he := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h,finrank_top] at he
  simp only [CSpace,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
  let u : Fin (n+1) → p.ker := fun i => ⟨v i,hv i⟩
  have hu : LinearIndependent ℂ u := LinearIndependent.of_comp p.ker.subtype hi
  have hh := hu.fintype_card_le_finrank
  rw [Fintype.card_fin] at hh
  change r + Module.finrank ℂ p.ker = m at he
  omega
end SharpPeriods.Sphere
