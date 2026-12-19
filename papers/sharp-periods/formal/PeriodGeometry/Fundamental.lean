module

public import PeriodGeometry.Connection
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-!
# Fundamental matrices and their duals

A fundamental matrix on the whole domain is obtained by
transporting the coordinate basis. The transpose of the dual
fundamental matrix is its inverse.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix SharpLN.LN SharpPeriods.Exponential

namespace SharpPeriods.Horizontal

variable {n r : ℕ} {U : Set (Space n)} {A : Fin n → Space n → Mat r}
  {F G : Space n → Mat r}

def Fundamental (U : Set (Space n)) (A : Fin n → Space n → Mat r) (F : Space n → Mat r) : Prop :=
  HolMat F U ∧ (∀ x ∈ U, ∀ j, dm j F x = A j x * F x) ∧ F 0 = 1

theorem Connection.fundamental (h : Connection A U) : ∃ F, Fundamental U A F := by
  choose X hX h0 using fun i : Fin r => h.solve ((1 : Mat r).col i)
  let F (x : Space n) : Mat r := fun a b => X b x a
  refine ⟨F,fun a b => (hX b).1 a,fun x hx j => ?_,?_⟩
  · ext a b
    exact congrFun ((hX b).2 j x hx) a
  · ext a b
    exact congrFun (h0 b) a

theorem Fundamental.apply (hF : Fundamental U A F) (v : Vector r) :
    Section U A (fun x => F x *ᵥ v) := by
  have hv : HolVec (fun _ => v) U := fun _ _ _ => analyticAt_const
  refine ⟨hF.1.act hv,fun j x hx => ?_⟩
  have h0 : dv j (fun _ => v) x = 0 := by ext; simp [dv,direction]
  rw [dv_act hF.1 hv hx, h0, mulVec_zero, add_zero, hF.2.1 x hx j, mulVec_mulVec]

theorem Connection.represent (h : Connection A U) (hF : Fundamental U A F)
    {X : Space n → Vector r} (hX : Section U A X) :
    ∀ x ∈ U, X x = F x *ᵥ X 0 := by
  have he : EqOn X (fun x => F x *ᵥ X 0) U :=
    h.unique hX (hF.apply (X 0)) (by simp [hF.2.2])
  exact fun _ hx => he hx

def dual (A : Fin n → Space n → Mat r) (j : Fin n) (x : Space n) : Mat r := -(A j x)ᵀ

theorem dm_dual {j : Fin n} (h : HolMat (A j) U) {x : Space n} (hx : x ∈ U) (i : Fin n) :
    dm i (dual A j) x = -(dm i (A j) x)ᵀ := by
  ext a b
  exact direction_eq_of_slice (h b a x hx).neg.differentiableAt i (slice_deriv (h b a x hx).differentiableAt i).neg

theorem Connection.dual (h : Connection A U) : Connection (Horizontal.dual A) U where
  isOpen := h.isOpen
  stable := h.stable
  origin := h.origin
  analytic := fun i a b x hx => (h.analytic i b a x hx).neg
  flat x hx i j := by
    have he := congrArg Matrix.transpose (h.flat x hx i j)
    simp only [transpose_add,transpose_mul] at he
    rw [dm_dual (h.analytic j) hx,dm_dual (h.analytic i) hx]
    simp only [Horizontal.dual,neg_mul_neg]
    have hh := congrArg (fun B : Mat r => B - (dm i (A j) x)ᵀ - (dm j (A i) x)ᵀ) he.symm
    convert hh using 1 <;> abel

theorem HolMat.mul (hf : HolMat F U) (hg : HolMat G U) : HolMat (fun x => F x * G x) U := by
  intro a b x hx
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun i _ => (hf a i x hx).mul (hg i b x hx)

theorem HolMat.transpose (hf : HolMat F U) : HolMat (fun x => (F x)ᵀ) U :=
  fun a b => hf b a

theorem dm_mul (hf : HolMat F U) (hg : HolMat G U) {x : Space n} (hx : x ∈ U) (j : Fin n) :
    dm j (fun y => F y * G y) x = dm j F x * G x + F x * dm j G x := by
  ext a b
  have hb : HolVec (fun y => (G y).col b) U := fun i => hg i b
  exact congrFun (dv_act (j := j) hf hb hx) a

theorem dm_transpose (F : Space n → Mat r) (x : Space n) (j : Fin n) :
    dm j (fun y => (F y)ᵀ) x = (dm j F x)ᵀ := rfl

theorem constant_matrix (h : ∀ j, Stable j U) (hf : HolMat F U)
    (he : ∀ x ∈ U, ∀ j, dm j F x = 0) : ∀ x ∈ U, F x = F 0 := by
  refine origin_induction h rfl fun x hx i hi => ?_
  rw [← hi]
  ext a b
  have hd : EqOn (direction i (fun x => F x a b)) (fun _ => 0) U :=
    fun _ hy => congrArg (fun M : Mat r => M a b) (he _ hy i)
  have hh := primitive_direction (h i) (hf a b) hx
  rw [primitive_congr (h i) hd hx] at hh
  exact sub_eq_zero.mp (by simpa [primitive,lineMean] using hh.symm)

theorem Connection.leftInverse (h : Connection A U) (hF : Fundamental U A F)
    (hG : Fundamental U (Horizontal.dual A) G) : ∀ x ∈ U, (G x)ᵀ * F x = 1 := by
  have he (x) (hx : x ∈ U) (j) : dm j (fun y => (G y)ᵀ * F y) x = 0 := by
    rw [dm_mul hG.1.transpose hF.1 hx,dm_transpose,hF.2.1 x hx,hG.2.1 x hx]
    simp [Horizontal.dual,transpose_mul,mul_assoc]
  simpa [hG.2.2,hF.2.2] using constant_matrix h.stable (hG.1.transpose.mul hF.1) he

theorem Connection.invertible (h : Connection A U) (hF : Fundamental U A F) :
    ∀ x ∈ U, IsUnit (F x) := by
  obtain ⟨G,hG⟩ := h.dual.fundamental
  intro x hx
  have he := h.leftInverse hF hG x hx
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b hab
  have hh := congrArg (fun v => (G x)ᵀ *ᵥ v) hab
  simpa only [mulVec_mulVec,he,one_mulVec] using hh

end SharpPeriods.Horizontal