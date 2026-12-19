module

public import PeriodGeometry.LocalFrame
public import PeriodAlteration.Atlas

@[expose] public section

/-!
# The rational action on projective alteration charts

The chart equation writes the denominator at infinity
times the transformed polynomial as a unit times a
marked monomial. It also clears every entry in the
rational logarithmic pullback of the original system.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.Lattice SharpPeriods.AlgebraicChart
open scoped Topology

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a j : ℕ} {A : Affine n a} {D : A.Disc}

theorem Eval.evaluate {t : Fin j → D.Ring} {f : Space (n+a) → Space j}
    (h : ∀ i, D.Eval (t i) (fun x => f x i)) (p : CPoly j) :
    D.Eval (eval₂ D.num t p) (fun x => eval (f x) p) := by
  induction p using MvPolynomial.induction_on with
  | C b => simp only [eval₂_C,eval_C]; exact D.eval_num b
  | add p q hp hq => simp only [eval₂_add,map_add]; exact hp.add hq
  | mul_X p i hp => simp only [eval₂_mul,eval₂_X,map_mul,eval_X]; exact hp.mul (h i)

end SharpPeriods.AlgebraicChart.Affine.Disc

namespace SharpPeriods.Horizontal.Ordinary

variable {n r : ℕ} (B : Ordinary n r)

abbrev Numerators (n r : ℕ) := Fin n → Matrix (Fin r) (Fin r) (CPoly n)

structure OnPrincipal (P : CPoly n) (C : Numerators n r) : Prop where
  into : {x | eval x P ≠ 0} ⊆ B.base
  eqn : ∀ x, eval x P ≠ 0 → ∀ i t q, B.left i x t q = eval x (C i t q) / eval x P

end SharpPeriods.Horizontal.Ordinary

namespace SharpPeriods.Alteration.Projective.Window

open AlgebraicChart.Affine.Disc

variable {n r : ℕ} {P : CPoly n} (W : Window P) (D : W.V.Disc)

def resolved := eval₂ D.num (fun i => D.pol (W.B.A.π i)) W.p.Q

def support := D.pol W.b * W.resolved D

theorem eval_resolved : D.Eval (W.resolved D) (fun x => pol W.p.Q (W.y x)) :=
  Eval.evaluate (fun i => D.eval_poly (W.B.A.π i)) W.p.Q

theorem support_identity :
    W.support D = (∏ i, D.marked i ^ W.B.A.e i) * D.pol W.B.A.unit := by
  apply ((D.eval_poly W.b).mul (W.eval_resolved D)).eq_of_near
    ((Eval.product Finset.univ fun i _ => (D.eval_marked i).pow (W.B.A.e i)).mul (D.eval_poly W.B.A.unit))
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [W.b_value]
  exact W.eqn hx

theorem supported : D.Support (W.support D) := by
  rw [W.support_identity]
  apply (Support.product _ _ fun i _ => (Support.marked (D := D) i).pow _).mul
  apply Support.of_unit
  rw [HolomorphicGerm.local_unit,D.pol_value]
  exact W.B.A.inv _ D.inside

def π (i : Fin n) := D.rat (W.map i)

def bar := eval₂Hom D.embed (W.π D)

theorem value_link (i : Fin n) : D.Link (W.support D) (W.π D i) (fun x => W.target x i) :=
  Link.quotient (W.supported D) (D.eval_poly (W.map i).num) (D.eval_poly W.b) (dvd_mul_right ..)

theorem derivative_link (i t : Fin n) :
    D.Link (W.support D) (D.calculus.diff i (W.π D t)) (W.V.logDeriv i (W.map t).value) :=
  Link.log_quotient (W.supported D) (D.eval_poly (W.map t).num) (D.eval_poly W.b)
    (eval_analytic _ _) (eval_analytic _ _) (dvd_mul_right ..) i

theorem polynomial_link (p : CPoly n) :
    D.Link (W.support D) (W.bar D p) (fun x => eval (W.target x) p) :=
  Link.poly (W.value_link D) p

theorem transformed : D.mapRing (W.resolved D) = D.mapRing (D.pol W.b)^W.p.k * W.bar D P := by
  have h₁ := Link.of_eval (c := W.support D) (W.eval_resolved D)
  have h₂ := ((Link.of_eval (D.eval_poly W.b)).pow W.p.k).mul (W.polynomial_link D P)
  refine (h₁.congr_on ?_).equal h₂ (W.supported D)
  intro x hx
  dsimp only
  rw [W.b_value,W.target_eq]
  exact W.p.eqn _ ((W.good_iff hx.1).mp hx).1

theorem den_ne : W.bar D P ≠ 0 := by
  have h := (W.supported D).map_ne
  rw [support,map_mul,transformed] at h
  exact right_ne_zero_of_mul (right_ne_zero_of_mul h)

theorem inv_link : D.Link (W.support D) (W.bar D P)⁻¹ (fun x => (eval (W.target x) P)⁻¹) := by
  have h := (W.supported D).map_ne
  rw [support,map_mul] at h
  have he : (W.bar D P)⁻¹ = D.mapRing (D.pol W.b)^W.p.k * (D.mapRing (W.resolved D))⁻¹ := by
    rw [transformed,_root_.mul_inv_rev,mul_left_comm,mul_inv_cancel₀ (pow_ne_zero _ (left_ne_zero_of_mul h)),mul_one]
  rw [he]
  refine (((Link.of_eval (D.eval_poly W.b)).pow W.p.k).mul
    (Link.inverse (W.supported D) (W.eval_resolved D) (dvd_mul_left ..))).congr_on ?_
  intro x hx
  have hn := ((W.good_iff hx.1).mp hx).1
  dsimp only
  rw [W.b_value,W.p.eqn _ hn,← W.target_eq,_root_.mul_inv_rev,mul_left_comm,
    mul_inv_cancel₀ (pow_ne_zero _ hn),mul_one]
  rfl

variable (C : Ordinary.Numerators n r)

def action : D.Actions r := fun i t q =>
  ∑ b, D.calculus.diff i (W.π D b) * (W.bar D (C b t q) / W.bar D P)

theorem linked {B : Ordinary n r} (h : B.OnPrincipal P C) : D.Linked B W.map (W.support D) (W.action D C) := by
  intro i t q
  have he (b : Fin n) : D.Link (W.support D) (W.bar D (C b t q) / W.bar D P)
      (fun x => B.left b (W.target x) t q) := by
    rw [div_eq_mul_inv]
    refine ((W.polynomial_link D _).mul (W.inv_link D)).congr_on ?_
    exact fun x hx => by rw [h.eqn _ (W.into hx),div_eq_mul_inv]
  refine (Link.sum Finset.univ (fun b _ => (W.derivative_link D i b).mul (he b))).congr ?_
  exact Eventually.of_forall fun _ => (combine_apply ..).symm

theorem local_model {B : Ordinary n r} (h : B.OnPrincipal P C)
    (hf : D.BoundaryLattices (W.action D C)) :
    ∃ (U : Set (Space (n+W.a))) (hu : IsOpen U), D.center ∈ U ∧
      ∃ l, ∃ M : (W.V.cut U hu).Model B l, M.map = W.map :=
  D.local_model (fun _ hx => W.regular hx) (fun _ hx => h.into (W.into hx))
    (W.supported D) (W.linked D C h) hf

end SharpPeriods.Alteration.Projective.Window

end

/-!
## Dominance and the chain rule in the function field

Every neighborhood of an alteration chart has image with
interior before the projective change of coordinates.
Consequently its rational map induces an embedding of the
function field. The algebraic pullback differentiates by
the same chain rule as its analytic evaluation.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.Lattice SharpPeriods.AlgebraicChart
open scoped Topology

namespace SharpPeriods.Horizontal.Principal

abbrev FunctionField (n : ℕ) := FractionRing (CPoly n)

variable {n : ℕ}

def coefficients : ℂ →+* FunctionField n := (algebraMap (CPoly n) (FunctionField n)).comp MvPolynomial.C

def partialDerivative (i : Fin n) : RingDerivative (CPoly n) where
  op := (pderiv i).toLinearMap.toAddMonoidHom
  product := fun _ _ => pderiv_mul ..

def ordinary : Calculus (FunctionField n) (Fin n) := RingDerivative.calculus partialDerivative

theorem ordinary_map (i : Fin n) (p : CPoly n) :
    ordinary.diff i (algebraMap (CPoly n) (FunctionField n) p) =
    algebraMap (CPoly n) (FunctionField n) (pderiv i p) := (partialDerivative i).value_embed p

end SharpPeriods.Horizontal.Principal

namespace SharpPeriods.Alteration.Projective.Window

open AlgebraicChart.Affine.Disc Horizontal.Principal

variable {n r : ℕ} {P : CPoly n} (W : Window P) (D : W.V.Disc)

theorem dominant {p : CPoly n} (hp : p ≠ 0) : W.bar D p ≠ 0 := by
  intro he
  have ho := (W.polynomial_link D p).observe Link.zero (W.supported D) he
  obtain ⟨T,hT,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ho
  obtain ⟨z,hz⟩ := W.B.A.dom D.center D.inside T hT
  obtain ⟨F⟩ := pull (i := W.i) hp
  apply nonzero_poly (mul_ne_zero W.p.mark.nonzero F.nonzero) z
  filter_upwards [isOpen_interior.mem_nhds hz] with y hy
  obtain ⟨x,⟨hx,ha⟩,rfl⟩ := interior_subset hy
  change eval (W.y x) (W.p.mark.Q * F.Q) = 0
  rw [map_mul]
  by_cases hg : x ∈ W.V.good
  · have hv := ((W.good_iff ha).mp hg).1
    have h₀ : pol p (W.target x) = 0 := h ⟨hx,hg⟩
    change _ * pol F.Q (W.y x) = 0
    rw [F.eqn _ hv,← W.target_eq,h₀,mul_zero,mul_zero]
  · have h₀ : eval (W.y x) W.p.mark.Q = 0 := not_ne_iff.mp (mt (W.B.A.good_iff ha).mpr hg)
    rw [h₀,zero_mul]

theorem injective : Function.Injective (W.bar D) := by
  intro p q h
  by_contra h'
  exact W.dominant D (sub_ne_zero.mpr h') (by rw [map_sub,h,sub_self])

def up : FunctionField n →+* D.Field := IsFractionRing.lift (W.injective D)

theorem up_pol (p : CPoly n) : W.up D (algebraMap (CPoly n) (FunctionField n) p) = W.bar D p :=
  IsFractionRing.lift_algebraMap _ p

theorem up_C (b : ℂ) : W.up D (coefficients b) = D.embed b := by
  rw [coefficients,RingHom.comp_apply,W.up_pol]
  exact eval₂_C ..

theorem chain_pol (i : Fin n) (p : CPoly n) :
    D.calculus.diff i (W.bar D p) = ∑ t, D.calculus.diff i (W.π D t) * W.bar D (pderiv t p) := by
  let H := D.calculus.diff i
  let f := W.bar D
  have hc (b : ℂ) : H (f (C b)) = 0 := by
    rw [show f (C b) = D.embed b from eval₂_C ..]
    change D.calculus.diff i (algebraMap _ _ (D.num b)) = _
    rw [← D.calculus.base_eq D.regular_ring,show D.calculus.base _ _ _ = _ from D.δ_num i b,map_zero]
  have hx (j : Fin n) : W.bar D (X j) = W.π D j := eval₂_X ..
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hc c
  | add p q hp hq =>
    simp only [(W.bar D).map_add,map_add,mul_add,Finset.sum_add_distrib,hp,hq]
  | mul_X p j hp =>
    have he : ∑ t, H (W.π D t) * f (pderiv t (X j)) = H (W.π D j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro t _ ht; simp [pderiv_X_of_ne ht.symm]
      · simp
    simp only [map_mul,D.calculus.product,hx,hp,pderiv_mul,(W.bar D).map_add]
    rw [← he,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem chain (i : Fin n) (u : FunctionField n) :
    D.calculus.diff i (W.up D u) = ∑ t, D.calculus.diff i (W.π D t) * W.up D (ordinary.diff t u) := by
  let f := W.up D
  let H := fun y : FunctionField n => ∑ t, D.calculus.diff i (W.π D t) * f (ordinary.diff t y)
  let E := fun y : FunctionField n => D.calculus.diff i (f y)
  let g := algebraMap (CPoly n) (FunctionField n)
  have hl (x y) : H (x*y) = H x * f y + f x * H y := by
    simp only [H,ordinary.product,f.map_add,map_mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have ht (p) : E (g p) = H (g p) := by
    simp only [E,H,f,g,ordinary_map,up_pol,chain_pol]
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (nonZeroDivisors (CPoly n)) u
  change E u = H u
  have hi : f (g b) ≠ 0 := by rw [W.up_pol]; exact W.dominant D (nonZeroDivisors.ne_zero b.property)
  have hh := ht a
  rw [← he,hl] at hh
  change D.calculus.diff i (f (u*g b)) = _ at hh
  rw [map_mul,D.calculus.product,show D.calculus.diff i (f (g b)) = H (g b) from ht b] at hh
  exact mul_right_cancel₀ hi (add_right_cancel hh)

end SharpPeriods.Alteration.Projective.Window