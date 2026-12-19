module

public import PeriodSphere.Rank
public import PeriodSphere.Level

@[expose] public section

/-!
# A closed polynomial form on each complex fiber
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open MvPolynomial

namespace System

variable {a n q : ℕ} (P : System a n q)

def scalar (s : CSpace a) (x : Point n q) :=
  P.weight s x * ∏ i : Fin n, 2 * Y x i.succ

def numerator := P.H * ∏ i : Fin n, 2 * X (.inl (.inr i.succ))

theorem scalar_eq (s : CSpace a) (x : Point n q) :
    P.scalar s x = eval (assign s x) P.numerator := by
  simp [scalar,numerator,weight,assign]

theorem scalar_smooth : ContDiff ℂ ⊤ (fun z : CSpace a × Point n q => P.scalar z.1 z.2) := by
  simp only [scalar_eq]
  exact smooth_eval _ smooth_assign

theorem smooth_scalar (s : CSpace a) : ContDiff ℂ ⊤ (P.scalar s) :=
  P.scalar_smooth.comp (f := fun x => (s,x)) (contDiff_const.prodMk contDiff_id)

/-- The polynomial weight times the wedge of the differentials
of the squared coordinates numbered 1 through n. -/
def omega (s : Space a) := form (decode (arity n q)) (P.scalar (read s)) (drops n q)

theorem omega_smooth (s : Space a) : ContDiff ℝ ⊤ (P.omega s) :=
  form_smooth _ (P.smooth_scalar _) _

theorem omega_apply (s : Space a) (x : Ambient n q) (v : Fin n → Ambient n q) :
    P.omega s x v = P.weight (read s) (read x) *
      (Matrix.of (fun i j : Fin n => 2 * Y (read x) j.succ * Y (read (v i)) j.succ)).det := by
  let u (j : Fin n) := 2 * Y (read x) j.succ
  let M := Matrix.of (fun i j : Fin n => Y (read (v i)) j.succ)
  have he : Matrix.of (fun i j : Fin n => 2 * Y (read x) j.succ * Y (read (v i)) j.succ) =
      M * Matrix.diagonal u := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact mul_comm _ _
  rw [he,Matrix.det_mul,Matrix.det_diagonal]
  change P.weight (read s) (read x) * (∏ j, u j) * M.det = _
  ring

theorem omega_closed (s : Space a) : Stokes.Agrees (P.bundle.locus s) (extDeriv (P.omega s)) 0 := by
  refine top_closed (F := P.system (read s)) (b := 1) (by unfold arity; omega)
    (fun x _ => (P.smooth_scalar _).differentiable (by simp) _)
    (fun x _ => (P.vertical _).differentiable (by simp) _) ?_ (fun x hx => hx)
  exact fun x hx => P.submersion hx

end System
end SharpPeriods.Sphere
