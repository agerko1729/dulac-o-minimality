import Short.LanguageWitness
import AbelFormalization.ProjectedZeroDefinabilityBridge

/-! Realization of each atomic relation as the projection of a family zero set. -/

noncomputable section
open AbelFormalization Set Function
namespace Short
set_option autoImplicit false

namespace AnalyticForm
variable {A : ℝ → ℝ} {n : ℕ} {f g : RealEuclideanFunction n}

theorem sub (hf : AnalyticForm A n f) (hg : AnalyticForm A n g) :
    AnalyticForm A n (f - g) := (analyticFamily_geometric A).sub_mem hf hg

theorem sq (hf : AnalyticForm A n f) : AnalyticForm A n (fun x ↦ f x ^ 2) :=
  (analyticFamily_geometric A).sq_mem hf

theorem coord (i : Fin n) : AnalyticForm A n (fun x ↦ x i) := affine (AffineMap.proj i)

theorem left (d : ℕ) (hf : AnalyticForm A n f) :
    AnalyticForm A (n+d) (fun x ↦ f (realEuclideanTakeLeft x)) :=
  hf.affine_comp (realEuclideanTakeLeftContinuousLinearMap n d).toLinearMap.toAffineMap

theorem right (d : ℕ) (hf : AnalyticForm A n f) :
    AnalyticForm A (d+n) (fun x ↦ f (realEuclideanTakeRight x)) := by
  let L : RealEuclidean (d+n) →ₗ[ℝ] RealEuclidean n :=
    { toFun := realEuclideanTakeRight, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact hf.affine_comp L.toAffineMap

theorem rightC0 (d : ℕ) (i : Fin n) :
    AnalyticForm A (d+n) (fun x ↦ C0 A (realEuclideanTakeRight x i)) := by
  rw [← Cr_zero A]
  exact (jet (A := A) 0 (AffineMap.proj i)).right d

end AnalyticForm

def Pz {n : ℕ} (A : ℝ → ℝ) (p : RealEuclidean n → Prop) : Prop :=
  IsProjectedZeroSet (analyticFamily A) {x | p x}

namespace Pz
variable {A : ℝ → ℝ} {n : ℕ} {p q : RealEuclidean n → Prop}
    {f g : RealEuclideanFunction n}

theorem congr (h : Pz A p) (he : ∀ x, p x ↔ q x) : Pz A q := by
  have heq : p = q := funext fun x ↦ propext (he x)
  rwa [← heq]

theorem both (h : Pz A p) (h' : Pz A q) : Pz A (fun x ↦ p x ∧ q x) :=
  IsProjectedZeroSet.inter (analyticFamily_geometric A) h h'

theorem every {d : ℕ} {r : Fin d → RealEuclidean n → Prop}
    (h : ∀ i, Pz A (r i)) : Pz A (fun x ↦ ∀ i, r i x) := by
  have aux (s : Finset (Fin d)) : Pz A (fun x ↦ ∀ i ∈ s, r i x) := by
    induction s using Finset.induction_on with
    | empty =>
        have ht : Pz A (fun _ : RealEuclidean n ↦ True) :=
          isProjectedZeroSet_univ (analyticFamily_geometric A)
        exact ht.congr (by simp)
    | @insert i s hi ih =>
        exact ((h i).both ih).congr (by simp)
  exact (aux Finset.univ).congr (by simp)

theorem existsVec {d : ℕ} (r : RealEuclidean n → RealEuclidean d → Prop)
    (h : Pz A (fun x : RealEuclidean (n+d) ↦
      r (realEuclideanTakeLeft x) (realEuclideanTakeRight x))) :
    Pz A (fun x ↦ ∃ y, r x y) := by
  have hh := IsProjectedZeroSet.existentialProjection (analyticFamily_geometric A) h
  simpa only [Pz, realEuclideanExistentialProjection, Set.mem_ofPred_eq,
    realEuclideanTakeLeft_append, realEuclideanTakeRight_append] using hh

theorem eqn (hf : AnalyticForm A n f) (hg : AnalyticForm A n g) :
    Pz A (fun x ↦ f x = g x) := by
  have h := isProjectedZeroSet_zeroSet (G := analyticFamily A) (hf.sub hg)
  simpa only [Pz, Pi.sub_apply, sub_eq_zero] using h

theorem lt (hf : AnalyticForm A n f) (hg : AnalyticForm A n g) :
    Pz A (fun x ↦ f x < g x) := by
  let hG := analyticFamily_geometric A
  exact IsProjectedZeroSet.binaryGraph_atom hG
    (hG.isProjectedZeroSet_graph hf) (hG.isProjectedZeroSet_graph hg)
    (isProjectedZeroSet_pair_lt hG)

theorem box {d : ℕ} (h : RealEuclideanFunction d) (hh : AnalyticOnNhd ℝ h (cube d))
    {x : RealEuclidean n → RealEuclidean d} {y : RealEuclideanFunction n}
    (hx : ∀ i, AnalyticForm A n (fun v ↦ x v i)) (hy : AnalyticForm A n y) :
    Pz A (fun v ↦ x v ∈ cube d ∧ y v = h (x v)) := by
  let r := fun v (w : RealEuclidean d) ↦
    (∀ i, x v i = rho (w i)) ∧ y v = h (fun i ↦ rho (w i))
  have h₁ (i : Fin d) : AnalyticForm A d (fun w ↦ rho (w i)) :=
    analyticFamily_box A (fun z ↦ z i) (fun z _ ↦ (ContinuousLinearMap.proj (R := ℝ) i).analyticAt z)
  have h₂ : AnalyticForm A d (fun w ↦ h (fun i ↦ rho (w i))) :=
    analyticFamily_box A h hh
  have hp : Pz A (fun v ↦ ∃ w, r v w) := by
    apply existsVec r
    exact (every (fun i ↦ eqn ((hx i).left d) ((h₁ i).right n))).both
      (eqn (hy.left d) (h₂.right n))
  exact hp.congr (fun v ↦ (box_witness_iff h (x v) (y v)).symm)

variable (hinj : Injective A) (heq : ∀ x, A (Real.exp x) = A x + 1)
include hinj heq

theorem exp (hf : AnalyticForm A n f) (hg : AnalyticForm A n g) :
    Pz A (fun x ↦ g x = Real.exp (f x)) := by
  have h₁ := AnalyticForm.const (A := A) (n := n+4) 1
  have hS (i : Fin 4) := ((AnalyticForm.coord (A := A) i).right n).sq
  have hC (i : Fin 4) := AnalyticForm.rightC0 (A := A) n i
  have hw : Pz A (fun v ↦ ∃ w, ExpWitness A (f v) (g v) w) := by
    apply existsVec (fun v w ↦ ExpWitness A (f v) (g v) w)
    exact (eqn (hf.left 4) ((hS 0).sub (hS 1))).both
      ((eqn (hC 2) ((hC 0).add h₁)).both
      ((eqn (hC 3) ((hC 1).add h₁)).both
      (eqn ((hg.left 4).mul (h₁.add (hS 3))) (h₁.add (hS 2)))))
  exact hw.congr (fun x ↦ (exp_witness_iff hinj heq (f x) (g x)).symm)

theorem inverse (hf : AnalyticForm A n f) (hg : AnalyticForm A n g) :
    Pz A (fun x ↦ A (g x) = f x) := by
  have h₁ := AnalyticForm.const (A := A) (n := n+2) 1
  have h₂ := AnalyticForm.const (A := A) (n := n+2) 2
  have hR (i : Fin 2) := (AnalyticForm.coord (A := A) i).right n
  have hC := AnalyticForm.rightC0 (A := A) n (1 : Fin 2)
  have hw : Pz A (fun v ↦ ∃ w, InvWitness A (f v) (g v) w) := by
    apply existsVec (fun v w ↦ InvWitness A (f v) (g v) w)
    exact (exp hinj heq (hg.left 2) (hR 0)).both
      ((exp hinj heq (hR 0) (h₁.add (hR 1).sq)).both
      (eqn hC ((hf.left 2).add h₂)))
  exact hw.congr (fun x ↦ (inverse_witness_iff heq (f x) (g x)).symm)

end Pz
end Short
