module

public import SharpLN.SmoothTargetChart
public import SharpLN.SmoothSections
public import SharpLN.DegreeCuts

@[expose] public section

/-!
# Polynomial cuts in target coordinates

Applying the inverse chart identifies all cut
differentials with the corresponding polynomial
gradients on the implicit tangent space.
-/

namespace SharpLN.SmoothSA

open Set Filter Function FiberDescent Degree Ordinary
open scoped Topology ContDiff

noncomputable section

set_option autoImplicit false

variable {m k q n D d : ℕ} {b η : ℝ} {p : Piece m k} {c : Presentation q b η D p}
  {P : Patch m d} {x : p.source} {ι : Type}

def wall (p : Piece m k) (f : ι → Pol m) (i : ι) (x : p.source) := MvPolynomial.eval (coords x.val) (f i)

namespace Patch.Target

variable (C : P.Target c x)

def Dinv := fderiv ℝ (Subtype.val ∘ C.inv) (p.map x)

theorem Dinv_mem (v : E k) : coords (C.Dinv v) ∈ P.plane (coords x.val) :=
  (level_deriv _ _ _).symm.trans (C.ker _)

theorem Dinv_project (v : E k) : c.L (c.A x.val (c.B x.val (C.Dinv v))) = v := by
  have h := C.project v
  rw [target_deriv c (c.included x.prop)] at h
  exact h

theorem Dinv_lift (v : Space m) (hv : v ∈ P.plane (coords x.val)) :
    C.Dinv (c.L (c.A x.val (c.B x.val (point v)))) = point v := by
  have h := C.lift (point v) ((level_deriv _ _ _).trans hv)
  rw [target_deriv c (c.included x.prop)] at h
  exact h

variable (f : ι → Pol m)

theorem wall_smooth (i : ι) : ContDiffAt ℝ 1 (wall p f i ∘ C.inv) (p.map x) := by
  let e := EuclideanSpace.equiv (Fin m) ℝ
  have he : ContDiff ℝ 1 ((fun y => MvPolynomial.eval y (f i)) ∘ e) :=
    ((smooth_polynomial _).of_le le_top).comp e.contDiff
  exact he.contDiffAt.comp _ (C.smooth.of_le (by simp))

theorem wall_deriv (i : ι) (v : E k) :
    fderiv ℝ (wall p f i ∘ C.inv) (p.map x) v = gradient (f i) (coords x.val) (coords (C.Dinv v)) := by
  let e := EuclideanSpace.equiv (Fin m) ℝ
  have he := e.hasFDerivAt.comp _ (C.smooth.differentiableAt (by simp)).hasFDerivAt
  have hh := ((polynomial_deriv (f i) _).comp _ he).fderiv
  simp only [comp_apply,C.center] at hh
  exact DFunLike.congr_fun hh v

theorem walls_deriv (a : Fin n → ι) (v : E k) (i : Fin n) :
    fderiv ℝ (fun y j => wall p f (a j) (C.inv y)) (p.map x) v i =
      gradient (f (a i)) (coords x.val) (coords (C.Dinv v)) := by
  have h : DifferentiableAt ℝ (fun y j => wall p f (a j) (C.inv y)) (p.map x) :=
    differentiableAt_pi.mpr fun j => (C.wall_smooth f _).differentiableAt (by simp)
  exact (DFunLike.congr_fun (fderiv_apply h i) v).symm.trans (C.wall_deriv f _ v)

theorem crossing (hs : p.source = P.sourceE) (hc : P.Crossing f) (a : Fin n → ι) (ha : Injective a)
    (hz : ∀ i, wall p f (a i) x = 0) :
    Surjective (fderiv ℝ (fun y j => wall p f (a j) (C.inv y)) (p.map x)) := by
  intro w
  have hx : x.val ∈ P.sourceE := hs ▸ x.prop
  obtain ⟨v,hv,he⟩ := hc.pullback ha (coords x.val) hx w
  refine ⟨c.L (c.A x.val (c.B x.val (point v))),funext fun i => ?_⟩
  rw [C.walls_deriv,C.Dinv_lift _ hv]
  exact he i (hz i)

end Patch.Target
end
end SharpLN.SmoothSA
