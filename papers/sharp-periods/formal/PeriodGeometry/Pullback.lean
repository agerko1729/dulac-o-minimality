module

public import PeriodGeometry.PullRules
public import PeriodGeometry.Germs

@[expose] public section

/-!
# Pulling an ordinary connection to a punctured polydisc

The coefficient in a divisor direction includes the Euler
multiplier. Flatness follows by pulling back a local frame and
commuting its lifted coordinate derivatives.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix Filter SharpLN.LN SharpPeriods.Exponential
open SharpPeriods.Boxes SharpPeriods.Boxes.Cover
open scoped Topology

namespace SharpPeriods.Horizontal

variable {n s k r : ℕ} {R : ℝ} {U : Set (Space n)}

theorem dm_congr {A B : Space n → Mat r} (ho : IsOpen U) (he : EqOn A B U)
    {x : Space n} (hx : x ∈ U) (i : Fin n) : dm i A x = dm i B x := by
  ext a b
  exact direction_congr ((ho.eventually_mem hx).mono
    (fun _ hy => congrArg (fun M : Mat r => M a b) (he hy))) i

theorem flat_of_frame {A : Fin n → Space n → Mat r} (ho : IsOpen U) (hA : ∀ j, HolMat (A j) U)
    {F G : Space n → Mat r} (hF : HolMat F U)
    (hG : ∀ x ∈ U, F x * G x = 1) (he : ∀ x ∈ U, ∀ j, dm j F x = A j x * F x) : Flat A U := by
  intro x hx i j
  have hh (i j) : dm i (dm j F) x = (dm i (A j) x + A j x * A i x)*F x := by
    have he' : EqOn (dm j F) (fun y => A j y * F y) U := fun _ hy => he _ hy j
    rw [dm_congr ho he' hx, dm_mul (hA j) hF hx, he x hx, Matrix.add_mul, Matrix.mul_assoc]
  have hs : dm i (dm j F) x = dm j (dm i F) x := by
    ext a b
    exact direction_swap (hF a b x hx) i j
  rw [hh,hh] at hs
  simpa only [Matrix.mul_assoc,hG x hx,Matrix.mul_one] using congrArg (fun M : Mat r => M * G x) hs

namespace Ordinary

variable (B : Ordinary k r)

/-- An analytic map into the base of the original connection. -/
structure Chart (n s : ℕ) (R : ℝ) where
  axes : s ≤ n
  radius : 1 < R
  map : Space n → Space k
  analytic : AnalyticOnNhd ℂ map (regularDisc n s R)
  into : MapsTo map (regularDisc n s R) B.base

namespace Chart

variable {B} (C : B.Chart n s R)

def coeff (j : Fin n) (z : Space n) :=
  combine (fun i => B.left i (C.map z)) (fun i => mixed s (fun y => C.map y i) z j)

theorem coeff_analytic (j : Fin n) : HolMat (C.coeff j) (regularDisc n s R) := by
  intro a b z hz
  simp only [coeff,combine_apply]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hi : AnalyticAt ℂ (fun y => C.map y i) z :=
    (proj_analytic i _).comp (C.analytic z hz)
  exact (mixed_analytic hi j).mul ((B.analytic i a b _ (C.into hz)).comp (C.analytic z hz))

def source (V : Set (Space k)) := regularDisc n s R ∩ C.map ⁻¹' V

theorem source_open {V : Set (Space k)} (hV : IsOpen V) : IsOpen (C.source V) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact inter_mem ((disc_open.inter regular_open).mem_nhds hz.1)
    ((C.analytic z hz.1).continuousAt (hV.mem_nhds hz.2))

theorem frame_eqn {V : Set (Space k)} (F : B.Frame V) {x : Space n} (hx : x ∈ C.source V)
    (j : Fin n) :
    md s j (fun y => F.forward (C.map y)) x = C.coeff j x * F.forward (C.map x) := by
  rw [coeff,combine_mul]
  ext a b
  have he (i) : direction i (fun y => F.forward y a b) (C.map x) =
      (B.left i (C.map x) * F.forward (C.map x)) a b :=
    congrArg (fun M : Mat r => M a b) (F.rule _ hx.2 i)
  simp only [md,combine_apply,mixed_pull (C.analytic _ hx.1).differentiableAt
    (F.analytic a b _ hx.2).differentiableAt,he]

theorem flat {x : Space n} (hx : x ∈ regularDisc n s R) (i j : Fin n) :
    md s i (C.coeff j) x + C.coeff j x * C.coeff i x =
      md s j (C.coeff i) x + C.coeff i x * C.coeff j x := by
  obtain ⟨V,ho,_,hv,⟨F⟩⟩ := B.frame (C.into hx)
  let U := proj s ⁻¹' C.source V
  have hU : IsOpen U := (C.source_open ho).preimage
    (continuous_iff_continuousAt.mpr fun w => (Cover.proj_analytic s w).continuousAt)
  let M := fun i => liftMatrix s (C.coeff i)
  let P := fun w => F.forward (C.map (proj s w))
  let Q := fun w => F.back (C.map (proj s w))
  have hm (i) : HolMat (M i) U :=
    fun a b w hw => (C.coeff_analytic i).lifted a b w hw.1.1
  have hg (a b) (y) (hy : y ∈ C.source V) : AnalyticAt ℂ (fun y => F.forward (C.map y) a b) y :=
    (F.analytic a b _ hy.2).comp (C.analytic y hy.1)
  have hp : HolMat P U := fun a b w hw => (hg a b _ hw).comp (Cover.proj_analytic s w)
  have hq (w) (hw : w ∈ U) : P w * Q w = 1 := mul_eq_one_symm (F.inv _ hw.2)
  have he (w) (hw : w ∈ U) (j) : dm j P w = M j w * P w := by
    have hd : dm j P w = md s j (fun y => F.forward (C.map y)) (proj s w) := by
      ext a b
      exact direction_eq_of_slice (hp a b w hw).differentiableAt j (proj_deriv (hg a b _ hw).differentiableAt j)
    exact hd.trans (C.frame_eqn F hw j)
  let w := principal s x
  have hw : proj s w = x := proj_principal hx.2
  have hw' : w ∈ U := by change proj s w ∈ C.source V; rw [hw]; exact ⟨hx,hv⟩
  have h := flat_of_frame hU hm hp hq he w hw' i j
  unfold M at h
  rw [dm_lift (C.coeff_analytic j) i hw'.1.1,dm_lift (C.coeff_analytic i) j hw'.1.1] at h
  simpa only [liftMatrix,hw] using h

def system : System n s r R :=
  ⟨C.axes,C.radius,C.coeff,C.coeff_analytic,fun _ hx => C.flat hx⟩

theorem section_pull {V : Set (Space k)} {X : Space k → Vector r} (hX : Section V B.left X) :
    C.system.BaseSection (C.source V) (fun y => X (C.map y)) := by
  refine ⟨fun a x hx => (hX.1 a _ hx.2).comp (C.analytic x hx.1), fun x hx j a => ?_⟩
  have he (i) : direction i (fun y => X y a) (C.map x) = (B.left i (C.map x) *ᵥ X (C.map x)) a :=
    congrFun (hX.2 i _ hx.2) a
  simp only [system,coeff,combine_act,mixed_pull (C.analytic _ hx.1).differentiableAt
    (hX.1 a _ hx.2).differentiableAt,he]

end Chart

end Ordinary

end SharpPeriods.Horizontal