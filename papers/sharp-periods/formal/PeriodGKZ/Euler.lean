module

public import PeriodGKZ.Derivatives

@[expose] public section

/-!
# Label and coordinate dilations of a polynomial moment
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GKZ

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat Flat.Volume Volumes

variable {m d l : ℕ} (h : Axis m l) (x : Space m d l)

def velocity (j : Slot m d l) := (mult h j : ℝ) * x j

def dilation : Factors m (l+2) := Pi.single h.swap (-1)

theorem dilate_label (a j : Fin (l+2)) :
    poly (decode (velocity (.inl a) x)) j = if j = a then poly (decode x) j else 0 := by
  simp only [poly,decode,velocity,mult,Equiv.symm_apply_apply]
  by_cases he : j = a <;> simp [he]

theorem dilate_coordinate (k : Fin m) (j : Fin (l+2)) :
    poly (decode (velocity (.inr k) x)) j = delta k (poly (decode x) j) := by
  simp only [poly,decode,velocity,mult,Equiv.symm_apply_apply,map_sum,delta_monomial,
    smul_monomial,smul_eq_mul]

theorem scale_equation : balance (poly (decode x)) (dilation h) = -poly (decode (velocity h x)) := by
  funext j
  simp only [balance_eq,Pi.neg_apply]
  cases h with
  | inl a =>
    rw [dilate_label]
    simp [dilation,action,Pi.single_apply,ite_mul,neg_ite]
  | inr k =>
    rw [dilate_coordinate]
    simp [dilation,action,Pi.single_apply,ite_mul]

def representative (u : J m d l) := mon ((number m d l).symm u)

theorem scale_value (u : J m d l) :
    evolve (dilation h) (representative u) = (-(weight h u : ℝ)/2) • representative u := by
  cases h with
  | inl a =>
    simp [evolve,dilation,Pi.single_apply,action,boundary,weight,smul_eq_C_mul,neg_div]
    ring
  | inr k =>
    have he (i : Fin m) : delta i ((dilation (l := l) (.inr k)) (.inl i)) = 0 := by
      by_cases h : i = k <;> simp [delta,dilation,h]
    have hw : -(weight (.inr k) u : ℝ)/2 =
        -((((number m d l).symm u).val k : ℝ)+1) := by simp [weight]; ring
    simp only [evolve,boundary,he,zero_add,hw]
    simp [dilation,action,Pi.single_apply,ite_mul,representative,mon,delta_monomial,
      smul_eq_C_mul]
    ring

variable {T : Pivot m d (l+2)} {x} (hx : x ∈ localSet T)

include hx in
theorem scaling (u : J m d l) :
    fderiv ℝ (moment (representative u)) x (velocity h x) =
      (-(weight h u : ℝ)/2) * moments x u := by
  rw [along hx]
  have hd := (Transport.pmoment_derivative T.open_regular T.unit_fields hx.1 hx.2
    (representative u)).2 _ _ _ (equations (scale_equation h x))
  rw [hd,← evolve_eq,scale_value]
  exact map_smul (Transport.functional T.unit_fields hx.1 hx.2) _ _

include hx in
theorem euler_eq (u : J m d l) :
    (∑ j, (↑(2*mult h j) : ℝ) * x j * dv j moments x u) +
      (weight h u : ℝ) * moments x u = 0 := by
  have hh := scaling h hx u
  rw [Flat.fderiv_coords] at hh
  simp only [_root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul] at hh
  have he (j) : (↑(2*mult h j) : ℝ) * x j * dv j moments x u =
      2*(Transport.dir j (moment (representative u)) x * velocity h x j) := by
    change _ * x j * Transport.dir j (moment (representative u)) x = _
    unfold velocity
    push_cast
    ring
  simp only [he,← Finset.mul_sum,hh]
  ring

end SharpPeriods.GKZ
