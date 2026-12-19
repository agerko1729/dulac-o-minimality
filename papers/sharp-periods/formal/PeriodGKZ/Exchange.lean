module

public import PeriodGKZ.Derivatives

@[expose] public section

/-!
# Quadratic box relations for every polynomial numerator

Two partial derivatives can be interchanged even when a
numerator exceeds the cutoff of the finite state system.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GKZ

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat Flat.Volume Volumes Transport Set

variable {m d l n b : ℕ} {T : Pivot m d (l+2)} {x : Space m d l} (hx : x ∈ localSet T)

include hx

theorem composite_diff {P : Place m d (l+2) → Poly m} (h : Shape P n b) :
    DifferentiableAt ℝ (fun y => moment (P (T.lift (decode y))) y) x := by
  let F := fun y : Space m d l => ∑ e : Power m n,
    (P (T.lift (decode y))).coeff e.val * moment (mon e) y
  have he : (fun y => moment (P (T.lift (decode y))) y) =ᶠ[nhds x] F :=
    Filter.mem_of_superset ((local_open T).mem_nhds hx) (fun y hy =>
      linear_expand _ (h.degree _) (functional T.unit_fields hy.1 hy.2))
  have hf : DifferentiableAt ℝ F x := by
    refine DifferentiableAt.fun_sum fun e _ => ?_
    have hd := (T.composite (h.coeff e.val) _ hx.1).differentiableAt
    exact (hd.comp x (reading m d l).differentiableAt).mul (differentiable hx _)
  exact hf.congr_of_eventuallyEq he

theorem twice (p : Poly m) (j : Slot m d l) :
    DifferentiableAt ℝ (dir j (moment p)) x := by
  let u := units ((index m d l).symm j)
  have h := evolve_shape (T.driver_shape u)
    (Shape.constant (a := 0) p le_rfl)
  apply (composite_diff hx h).congr_of_eventuallyEq
  exact Filter.mem_of_superset ((local_open T).mem_nhds hx) fun _ hy => lifted hy p j

theorem mixed (p : Poly m) (i j : Slot m d l) :
    dir i (dir j (moment p)) x = dir j (dir i (moment p)) x :=
  Flat.dir_comm (Filter.mem_of_superset ((local_open T).mem_nhds hx)
    (fun _ hy => differentiable hy p)) (twice hx p) i j

theorem shift_inner (p : Poly m) (i : Slot m d l) (a : Fin (l+2)) (j : Power m d) :
    dir i (dir (atSlot a j) (moment p)) x =
      dir i (dir (atSlot a (origin m d)) (moment (p*mon j))) x := by
  have he : dir (atSlot a j) (moment p) =ᶠ[nhds x]
      dir (atSlot a (origin m d)) (moment (p*mon j)) :=
    Filter.mem_of_superset ((local_open T).mem_nhds hx) fun _ hy => shift hy p a j
  exact congrArg (fun g : Space m d l →L[ℝ] ℝ => g (Pi.single i 1)) he.fderiv_eq

theorem collect (p : Poly m) (a b : Fin (l+2)) (i j : Power m d) :
    dir (atSlot a i) (dir (atSlot b j) (moment p)) x =
      dir (atSlot b (origin m d)) (dir (atSlot a (origin m d))
        (moment (p * monomial (i.val+j.val) 1))) x := by
  rw [shift_inner hx,mixed hx,shift_inner hx]
  rw [mul_assoc,mul_comm (mon j),mon,mon,monomial_mul_monomial,one_mul]

theorem exchange (p : Poly m) (a b : Fin (l+2)) (i j k t : Power m d)
    (h : i.val+j.val = k.val+t.val) :
    dir (atSlot a i) (dir (atSlot b j) (moment p)) x =
      dir (atSlot a k) (dir (atSlot b t) (moment p)) x := by
  rw [collect hx p a b i j,collect hx p a b k t,h]

end SharpPeriods.GKZ
