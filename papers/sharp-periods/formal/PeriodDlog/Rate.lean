module

public import PeriodDlog.Euler
public import PeriodDlog.Locus

@[expose] public section

/-!
# Extension across a coordinate hyperplane

The logarithmic derivative of a pulled-back homogeneous
form is the exponent of the coordinate plus an Euler
derivative divided by a polynomial unit.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Dlog

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Finset Matrix Set MvPolynomial SharpPeriods.AlgebraicChart SharpPeriods.Horizontal Filter

namespace Forms.Frame

variable {n p : ℕ} {A : Forms n p} (F : A.Frame)

def measurement (i : Fin p) (x : Space p) := (A.linear *ᵥ F.full x) i

theorem monom (i : Fin p) : F.measurement i = fun x => eval x (suffix p (F.rank i)) * eval x (F.unit i) :=
  funext fun v => F.factor v i

theorem analytic_measurement (i : Fin p) (x : Space p) : AnalyticAt ℂ (F.measurement i) x := by
  rw [monom]
  exact (eval_analytic ..).mul (eval_analytic ..)

def rate (k i : Fin p) (v : Space p) :=
  indicator (F.rank i) k + eval v (X k * pderiv k (F.unit i)) / eval v (F.unit i)

theorem rate_zero {v : Space p} {k : Fin p} (h : v k = 0) (i : Fin p) :
    F.rate k i v = indicator (F.rank i) k := by simp [rate,h]

theorem measure_delta {v : Space p} (h : v ∈ F.domain) (k i : Fin p) :
    delta v k (F.measurement i) = F.rate k i v * F.measurement i v := by
  have hn : eval v (F.unit i) ≠ 0 := h i
  rw [monom,delta_mul _ _ (eval_analytic ..).differentiableAt (eval_analytic ..).differentiableAt,
    suffix_delta _ _ (F.rank i) (F.order.symm i).isLt.le,delta_eval,rate]
  field_simp

def image (i : Fin p) (x : Space p) := A.vector (point F.map x) i

theorem image_eq (i : Fin p) {v : Space p} (h : v ∈ F.good) :
    F.image i v = F.measurement i v / F.measurement A.reference v := by
  rw [image,projected _ h,lead,← A.anchor (F.full v)]
  rfl

theorem image_eventually (i : Fin p) {v : Space p} (h : v ∈ F.good) :
    F.image i =ᶠ[nhds v] (fun x => F.measurement i x / F.measurement A.reference x) := by
  filter_upwards [F.good_open.mem_nhds h] with x hx
  exact F.image_eq i hx

theorem image_diff (i : Fin p) {v : Space p} (h : v ∈ F.good) : DifferentiableAt ℂ (F.image i) v :=
  (((F.analytic_measurement i v).div (F.analytic_measurement A.reference v)
    (measurement_ne h _)).congr (F.image_eventually i h).symm).differentiableAt

theorem image_delta {v : Space p} (h : v ∈ F.good) (k i : Fin p) :
    delta v k (F.image i) = (F.rate k i v - F.rate k A.reference v) * F.image i v := by
  have he : (fun x => F.image i x * F.measurement A.reference x) =ᶠ[nhds v] F.measurement i := by
    filter_upwards [F.good_open.mem_nhds h] with x hx
    rw [F.image_eq i hx]
    exact div_mul_cancel₀ _ (measurement_ne hx _)
  have hh : delta v k (fun x => F.image i x * F.measurement A.reference x) =
      delta v k (F.measurement i) := by rw [delta,delta,direction_congr he]
  rw [delta_mul _ _ (F.image_diff _ h) (F.analytic_measurement ..).differentiableAt,
    measure_delta F h.1,measure_delta F h.1,← he.self_of_nhds] at hh
  apply mul_right_cancel₀ (show F.measurement A.reference v ≠ 0 from measurement_ne h _)
  linear_combination hh

end Forms.Frame

end SharpPeriods.Dlog
