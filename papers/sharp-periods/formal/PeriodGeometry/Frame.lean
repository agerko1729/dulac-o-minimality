module

public import PeriodGeometry.Fundamental

@[expose] public section

/-!
# Local frames of an ordinary flat connection

On an arbitrary complex open set, translate a small polydisc
to the origin and solve there. This supplies both a frame and
its holomorphic inverse around every parameter point.
-/

noncomputable section

set_option autoImplicit false

open Set Metric Matrix SharpLN.LN SharpPeriods.Exponential

namespace SharpPeriods.Horizontal

variable {n r : ℕ} {U V : Set (Space n)}

structure Ordinary (n r : ℕ) where
  base : Set (Space n)
  isOpen : IsOpen base
  left : Fin n → Space n → Mat r
  analytic : ∀ j, HolMat (left j) base
  flat : Flat left base

def translate (z : Space n) (A : Space n → Mat r) (x : Space n) := A (x+z)

theorem HolMat.translate {A : Space n → Mat r} (ha : HolMat A U) (z : Space n)
    (hm : ∀ x ∈ V, x+z ∈ U) : HolMat (translate z A) V :=
  fun i j x hx => (ha i j _ (hm x hx)).comp (f := fun y => y+z) (analyticAt_id.add analyticAt_const)

theorem dm_translate {A : Space n → Mat r} (ha : HolMat A U) {z x : Space n}
    (hx : x+z ∈ U) (j : Fin n) : dm j (translate z A) x = dm j A (x+z) := by
  ext a b
  have hd := (ha a b _ hx).differentiableAt.hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℂ) x).add_const z)
  exact congrArg (fun L : Space n →L[ℂ] ℂ => L (Pi.single j 1)) hd.fderiv

theorem ball_stable {R : ℝ} (j : Fin n) (hR : 0 < R) : Stable j (ball 0 R) := by
  intro x hx t ht
  rw [mem_ball,dist_pi_lt_iff hR] at hx ⊢
  intro k
  by_cases h : k = j
  · subst k
    simp only [ray_eval,Pi.zero_apply,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by simpa using hx j)
  · rw [ray_off _ _ _ h]
    exact hx k

namespace Ordinary

variable (B : Ordinary n r)

structure Frame (V : Set (Space n)) where
  forward : Space n → Mat r
  back : Space n → Mat r
  analytic : HolMat forward V
  analytic_back : HolMat back V
  inv : ∀ z ∈ V, back z * forward z = 1
  rule : ∀ z ∈ V, ∀ j, dm j forward z = B.left j z * forward z
  rule_back : ∀ z ∈ V, ∀ j, dm j back z = -(back z * B.left j z)

theorem at_ball {z : Space n} {R : ℝ} (hR : 0 < R) (h : ball z R ⊆ B.base) :
    Nonempty (B.Frame (ball z R)) := by
  have hu : ∀ x ∈ ball (0 : Space n) R, x+z ∈ B.base :=
    fun _ hx => h (by simpa [mem_ball,dist_eq_norm] using hx)
  have hv : ∀ x ∈ ball z R, x + -z ∈ ball 0 R :=
    fun _ hx => by simpa [mem_ball,dist_eq_norm,sub_eq_add_neg] using hx
  let A := fun j => translate z (B.left j)
  have hc : Connection A (ball 0 R) :=
    ⟨isOpen_ball,fun i => ball_stable i hR,mem_ball_self hR,fun i => (B.analytic i).translate z hu,by
      intro x hx i j
      unfold A
      rw [dm_translate (B.analytic j) (hu x hx),dm_translate (B.analytic i) (hu x hx)]
      exact B.flat (x+z) (hu x hx) i j⟩
  obtain ⟨F,hF⟩ := hc.fundamental
  obtain ⟨G,hG⟩ := hc.dual.fundamental
  refine ⟨⟨translate (-z) F,translate (-z) (fun x => (G x)ᵀ),
    hF.1.translate (-z) hv,hG.1.transpose.translate (-z) hv,fun x hx => hc.leftInverse hF hG _ (hv x hx),
    ?_,?_⟩⟩
  · intro x hx j
    rw [dm_translate hF.1 (hv x hx),hF.2.1 _ (hv x hx)]
    simp [A,translate]
  · intro x hx j
    rw [dm_translate hG.1.transpose (hv x hx),dm_transpose,hG.2.1 _ (hv x hx)]
    simp [A,translate,dual,transpose_mul]

theorem frame {z : Space n} (hz : z ∈ B.base) :
    ∃ V, IsOpen V ∧ V ⊆ B.base ∧ z ∈ V ∧ Nonempty (B.Frame V) := by
  obtain ⟨R,hR,h⟩ := Metric.isOpen_iff.mp B.isOpen z hz
  exact ⟨ball z R,isOpen_ball,h,mem_ball_self hR,B.at_ball hR h⟩

theorem Frame.apply {B : Ordinary n r} (F : B.Frame V) (v : Vector r) :
    Section V B.left (fun x => F.forward x *ᵥ v) := by
  have hv : HolVec (fun _ => v) V := fun _ _ _ => analyticAt_const
  refine ⟨F.analytic.act hv,fun j x hx => ?_⟩
  have h0 : dv j (fun _ => v) x = 0 := by ext; simp [dv,direction]
  rw [dv_act F.analytic hv hx, h0, mulVec_zero, add_zero, F.rule x hx j, mulVec_mulVec]

end Ordinary

end SharpPeriods.Horizontal