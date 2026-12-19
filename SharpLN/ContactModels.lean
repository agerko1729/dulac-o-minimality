module

public import SharpLN.ContactRows

@[expose] public section

/-!
# Contact models for independent products (§6)
-/

namespace SharpLN.Presentation.ContactModel

open LN Function Set Filter SmoothSA FiberDescent
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {m n d e : ℕ} {W H : Set (RealSpace m)} {X Y : Set (RealSpace n)}
  (P : ContactModel W H d)

def mono (h : d ≤ e) : ContactModel W H e := { P with rows := fun i => (P.rows i).mono h }

def free (m : ℕ) : ContactModel (univ : Set (RealSpace m)) univ 1 where
  f _ := 0
  exact _ _ := iff_of_true (mem_univ _) rfl
  rows _ := (ContactRow.polynomial (BExpr.const (d := 0) 0)).some

def product (Q : ContactModel X Y d) : ContactModel (joinSet W X) (joinSet H Y) d := by
  let f := fun z => join (P.f (project (left m n) z),Q.f (project (right m n) z))
  have h₁ (z) : project (left m n) (f z) = P.f (project (left m n) z) := left_join _ _
  have h₂ (z) : project (right m n) (f z) = Q.f (project (right m n) z) := right_join _ _
  refine ⟨f,?_,?_⟩
  · intro z hz
    change _ ∈ H ∧ _ ∈ Y ↔ f z = 0
    rw [P.exact _ hz.1,Q.exact _ hz.2,← h₁,← h₂]
    constructor
    · rintro ⟨h,h'⟩
      exact funext (Fin.addCases (fun i => congrFun h i) (fun i => congrFun h' i))
    · intro h
      rw [h]; exact ⟨rfl,rfl⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have he : (fun z => f z (Fin.castAdd n j)) = (fun z => P.f z j) ∘ project (left m n) :=
        funext fun z => congrFun (h₁ z) j
      rw [he]
      exact (P.rows j).preimage _ inter_subset_left (fun z => (h₁ z).symm)
    · have he : (fun z => f z (Fin.natAdd m j)) = (fun z => Q.f z j) ∘ project (right m n) :=
        funext fun z => congrFun (h₂ z) j
      rw [he]
      exact (Q.rows j).preimage _ inter_subset_right (fun z => (h₂ z).symm)

def field (x : RealSpace m) : RealSpace m →L[ℝ] RealSpace m :=
  ContinuousLinearMap.pi (fun i => (P.rows i).row x)

def test (x v : RealSpace m) (i : Fin m) := (P.rows i).test x v

theorem kernel (x : RealSpace m) (hx : x ∈ W) (v : RealSpace m) :
    v ∈ (P.field x).ker ↔ P.test x v = 0 := by
  change P.field x v = 0 ↔ P.test x v = 0
  simp only [funext_iff,Pi.zero_apply]
  exact forall_congr' fun i => (P.rows i).ker x hx v

theorem kernel_cost {σ : Type} {x v : (σ → ℝ) → RealSpace m}
    (hx : BExprs 1 x) (hv : BExprs 1 v) :
    SignBudget id {y | P.test (x y) (v y) = 0} (m+d) := by
  have hh : BExprs d (fun y => P.test (x y) (v y)) := fun i => (P.rows i).pol hx hv
  simpa using hh.zero

theorem smooth {x : RealSpace m} (hx : x ∈ W) : ContDiffAt ℝ 1 P.f x :=
  contDiffAt_pi.mpr (fun i => (P.rows i).smooth x hx)

theorem continuousAt {x : RealSpace m} (hx : x ∈ W) : ContinuousAt P.field x := by
  let A : (Fin m → RealSpace m →L[ℝ] ℝ) →ₗ[ℝ] (RealSpace m →L[ℝ] RealSpace m) := {
    toFun := ContinuousLinearMap.pi
    map_add' _ _ := by ext; rfl
    map_smul' _ _ := by ext; rfl }
  exact A.continuous_of_finiteDimensional.continuousAt.comp
    (continuousAt_pi.mpr (fun i => (P.rows i).cont x hx))

theorem error {x : RealSpace m} (hx : x ∈ W) (hh : x ∈ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x, ‖fderiv ℝ P.f y-P.field y‖ ≤ M*‖P.f y‖ := by
  choose M hp hm using fun i => (P.rows i).error x hx ((P.exact x hx).mp hh)
  let N := ∑ i, M i
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ => hp i
  have hM (i : Fin m) : M i ≤ N := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  refine ⟨N,hN,?_⟩
  filter_upwards [eventually_all.mpr hm,(P.smooth hx).eventually (by simp)] with y hy hf
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
  have h := ((fderiv ℝ (fun z => P.f z i) y - (P.rows i).row y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hy i).trans
      (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _))) (norm_nonneg _))
  rw [fderiv_apply (hf.differentiableAt one_ne_zero) i] at h
  exact h

end

end SharpLN.Presentation.ContactModel
