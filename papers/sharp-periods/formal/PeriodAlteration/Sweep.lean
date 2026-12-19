module

public import PeriodAlteration.Tree

@[expose] public section

/-!
# The monic equation after changing the vertical direction
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Bounded order of a monic family on a lifted chart
-/

section Cylinder

namespace Blow

open Probe Clusters

variable {n d D k : ℕ} {P : Probe.Source n d D} (S : Projection P)
  {I : Type} {U : Ultrafilter I} {v : I → Cyl n} {x : Space n} {b : ℂ}

def familyValue (P : Probe.Source n d D) (p : Cyl n) := (form (P.family p.1)).eval p.2

theorem cylinder (h : Solved n U (fun i => (v i).1) x (pol S.A) k) (hv : Tendsto v U (𝓝 (x,b))) :
    Solved (n+1) U v (x,b) (familyValue P) (limit (k*common d) d 0) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨z,hz,he,hsep⟩ := S.roots A.regular hA
  let B := Passage.ramify A.tends (common_pos d)
  let C := Passage.product hv (A.comp B)
  let f (i : Fin d) (x : Space n) := z x i
  have hs : Separated (k*common d) Finset.univ f :=
    ⟨fun i _ => hz.post (axis_poly i),fun i _ j _ => hsep i j⟩
  have hd := separates n U (Fin d) _ 0 C.seq b C.tends Finset.univ f (fun _ => 1) hs
    (Bounded.unit (.const _ _) one_ne_zero)
  simp only [one_mul,Finset.card_fin] at hd
  apply solve C
  apply hd.congr
  filter_upwards [continuousAt_fst.eventually he] with p hp
  change lin Finset.univ f p = (form (P.family (A.π (powers (common d) p.1)))).eval p.2
  rw [hp]
  simp [lin,Probe.factors,f,Polynomial.eval_prod]
end Blow

end Cylinder

/-!
## Tracking the top homogeneous part under a linear substitution
-/

section Leading

namespace Sweep

open Polynomial

variable {n r k j : ℕ}

abbrev Poly (n : ℕ) := Polynomial (Boxes.CPoly n)

def weight (a : Fin n →₀ ℕ) := a.sum fun _ l => l

def top (P : Boxes.CPoly n) : Boxes.CPoly n :=
  ∑ a ∈ P.support.filter (fun a => weight a = P.totalDegree), MvPolynomial.monomial a (P.coeff a)

theorem top_ne {P : Boxes.CPoly n} (hp : P ≠ 0) : top P ≠ 0 := by
  classical
  have hh : P.support.Nonempty := by simpa using hp
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup _ hh weight
  have hi' : i ∈ P.support.filter (fun a => weight a = P.totalDegree) :=
    Finset.mem_filter.mpr ⟨hi,he.symm⟩
  have he' : (top P).coeff i = P.coeff i := by
    simp [top,MvPolynomial.coeff_monomial,hi']
  intro hz
  rw [hz,AddMonoidAlgebra.coeff_zero] at he'
  exact MvPolynomial.mem_support_iff.mp hi he'.symm

structure Lead (d : ℕ) (a : ℂ) (p : Poly n) : Prop where
  deg : p.natDegree ≤ d
  top : p.coeff d = MvPolynomial.C a
  low : Probe.Low d p

variable {a b : ℂ} {p q : Poly n}

theorem Lead.enlarge (h : Lead k a p) (hle : k ≤ j) : Lead j (if k = j then a else 0) p := by
  by_cases he : k = j
  · subst j; simpa using h
  refine ⟨h.deg.trans hle,?_,fun i => (h.low i).trans hle⟩
  have hd := h.deg
  simp [he,coeff_eq_zero_of_natDegree_lt (p := p) (by omega : p.natDegree < j)]

theorem Lead.const (a : ℂ) : Lead (n := n) 0 a (C (MvPolynomial.C a)) :=
  ⟨by simp,by simp,Probe.Low.const (by simp)⟩

theorem Lead.mul (h : Lead k a p) (h' : Lead j b q) : Lead (k+j) (a*b) (p*q) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.deg h'.deg),
    by rw [coeff_mul_add_eq_of_natDegree_le h.deg h'.deg,h.top,h'.top,map_mul],h.low.mul h'.low⟩

theorem Lead.pow (h : Lead 1 a p) (j : ℕ) : Lead j (a^j) (p^j) := by
  induction j with
  | zero => simpa using Lead.const (n := n) 1
  | succ j ih => simpa [pow_succ] using ih.mul h

theorem Lead.prod {L : Type*} (s : Finset L) {a : L → ℂ} {p : L → Poly n} {k : L → ℕ}
    (h : ∀ i ∈ s, Lead (k i) (a i) (p i)) :
    Lead (∑ i ∈ s, k i) (∏ i ∈ s, a i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lead.const (n := n) 1
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Lead.sum {L : Type*} (s : Finset L) {a : L → ℂ} {p : L → Poly n}
    (h : ∀ i ∈ s, Lead k (a i) (p i)) : Lead k (∑ i ∈ s, a i) (∑ i ∈ s, p i) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun i hi => (h i hi).deg),?_,
    Probe.Low.sum _ (fun i hi => (h i hi).low)⟩
  rw [finsetSum_coeff,map_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).top

end Sweep

end Leading

/-!
## An affine shear making the polynomial monic up to a constant
-/

section Sweep

namespace Sweep

open Polynomial

variable {n : ℕ}

def origin (n : ℕ) : Fin (n+1) → Boxes.CPoly n := Fin.snoc MvPolynomial.X 0

theorem origin_deg (i : Fin (n+1)) : (origin n i).totalDegree ≤ 1 := by
  cases i using Fin.lastCases <;> simp [origin]

theorem origin_eval (x : Space n) (i : Fin (n+1)) : pol (origin n i) x = joinL n (x,0) i := by
  cases i using Fin.lastCases <;> simp [origin,pol]

def lines (z : Space (n+1)) (i : Fin (n+1)) : Poly n :=
  C (origin n i) + C (MvPolynomial.C (z i))*X

theorem lines_lead (z : Space (n+1)) (i : Fin (n+1)) : Lead 1 (z i) (lines z i) := by
  have he : Probe.Low 0 (C (MvPolynomial.C (z i)) : Poly n) := Probe.Low.const (by simp)
  refine ⟨(natDegree_add_le ..).trans (max_le (by simp) (natDegree_mul_le.trans (by simp))),
    by simp [lines],(Probe.Low.const (origin_deg i)).add (he.mul (Probe.Low.x (k := 1)))⟩

def term (z : Space (n+1)) (b : ℂ) (a : Fin (n+1) →₀ ℕ) : Poly n :=
  C (MvPolynomial.C b) * ∏ j ∈ a.support, (lines z j)^(a j)

theorem term_lead (z : Space (n+1)) (b : ℂ) (a : Fin (n+1) →₀ ℕ) :
    Lead (weight a) (pol (MvPolynomial.monomial a b) z) (term z b a) := by
  have he := Lead.prod a.support (fun j _ => (lines_lead z j).pow (a j))
  have ht := (Lead.const b).mul he
  simpa only [zero_add,weight,Finsupp.sum,pol,MvPolynomial.eval_monomial,Finsupp.prod,term] using ht

def slice (P : Boxes.CPoly (n+1)) (z : Space (n+1)) : Poly n :=
  ∑ a ∈ P.support, term z (P.coeff a) a

theorem slice_lead (P : Boxes.CPoly (n+1)) (z : Space (n+1)) :
    Lead P.totalDegree (pol (top P) z) (slice P z) := by
  have hh := Lead.sum P.support (fun a ha => (term_lead z (P.coeff a) a).enlarge (MvPolynomial.le_totalDegree ha))
  simpa only [slice,pol,top,map_sum,Finset.sum_filter,apply_ite,map_zero] using hh

def direction (z : Space (n+1)) (p : Cyl n) := joinL n (p.1,0) + p.2 • z

theorem direction_eq (z : Space (n+1)) (p : Cyl n) :
    direction z p = joinL n (shear 0 (splitL n z) p) := by
  simp [direction,shear]

theorem slice_eval (P : Boxes.CPoly (n+1)) (z : Space (n+1)) (p : Cyl n) :
    (slice P z).eval₂ (MvPolynomial.eval p.1) p.2 = pol P (direction z p) := by
  let e := eval₂RingHom (MvPolynomial.eval p.1) p.2
  have hl (i) : e (lines z i) = direction z p i := by
    simp only [lines,e,coe_eval₂RingHom,eval₂_add,eval₂_C,eval₂_mul,eval₂_X,MvPolynomial.eval_C,
      direction,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← origin_eval,pol]
    rw [mul_comm]
  change e (slice P z) = MvPolynomial.eval _ P
  conv_rhs => rw [P.as_sum]
  rw [slice,map_sum,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [term,map_mul,map_prod,map_pow,hl,MvPolynomial.eval_monomial,Finsupp.prod]
  simp [e]

theorem pick {P : Boxes.CPoly (n+1)} (hP : P ≠ 0) :
    ∃ z, pol (top P) z ≠ 0 ∧ (splitL n z).2 ≠ 0 := by
  by_contra! h
  apply nonzero_poly (mul_ne_zero (top_ne hP) (MvPolynomial.X_ne_zero (R := ℂ) (Fin.last n))) 0
  refine .of_forall fun x => ?_
  simp only [map_mul,MvPolynomial.eval_X,mul_eq_zero]
  by_cases hx : pol (top P) x = 0
  · exact .inl hx
  exact .inr (h x hx)
end Sweep

end Sweep

/-!
## The monic equation after changing the vertical direction
-/

section MonicSource

namespace Sweep

open Polynomial Probe Clusters

variable {n : ℕ} (P : Boxes.CPoly (n+1)) (z : Space (n+1))

def monic : Source n P.totalDegree P.totalDegree where
  c i := MvPolynomial.C (-(pol (top P) z)⁻¹) * (slice P z).coeff i.val
  deg i := by
    refine (MvPolynomial.totalDegree_mul ..).trans ?_
    simpa only [MvPolynomial.totalDegree_C,zero_add] using (slice_lead P z).low i.val

theorem monic_poly (hz : pol (top P) z ≠ 0) (x : Space n) :
    (slice P z).map (MvPolynomial.eval x) =
      C (pol (top P) z) * form ((monic P z).family x) := by
  have ht := slice_lead P z
  ext j
  rw [coeff_map,coeff_C_mul,form_coeff]
  by_cases hj : j < P.totalDegree
  · simp only [dite_eq_left hj,Source.family,monic,pol,map_mul,MvPolynomial.eval_C,neg_mul,neg_neg]
    rw [← mul_assoc,mul_inv_cancel₀ (show MvPolynomial.eval z (top P) ≠ 0 from hz),one_mul]
  by_cases he : j = P.totalDegree
  · subst j; simp [ht.top]
  have hd := ht.deg
  simp [hj,he,coeff_eq_zero_of_natDegree_lt (p := slice P z) (by omega : (slice P z).natDegree < j)]

theorem monic_eq (hz : pol (top P) z ≠ 0) (p : Cyl n) :
    pol P (direction z p) = Blow.familyValue (monic P z) p * pol (top P) z := by
  rw [← slice_eval,← eval_map,monic_poly P z hz,eval_mul,eval_C,mul_comm]
  rfl

def back (x : Space (n+1)) := unshear 0 (splitL n z) (splitL n x)

theorem back_left (h : (splitL n z).2 ≠ 0) : Function.LeftInverse (back z) (direction z) := by
  intro x
  rw [back,direction_eq,split_join]
  exact shear_left h _

theorem back_right (h : (splitL n z).2 ≠ 0) : Function.RightInverse (back z) (direction z) := by
  intro x
  rw [direction_eq,back,shear_right h,join_split]

def passage {I : Type} {U : Ultrafilter I} {v : I → Space (n+1)} {x : Space (n+1)}
    (hz : (splitL n z).2 ≠ 0) (hv : Tendsto v U (𝓝 x)) : Passage U v x (back z x) :=
  Passage.inverse hv (a := direction z) (b := back z) (back_right z hz x) (back_left z hz)
    (back_right z hz) (by unfold back unshear; fun_prop)
    (by
      rw [show direction z = fun p => joinL n (shear 0 (splitL n z) p) from funext (direction_eq z)]
      exact ((shear_poly _ _).post (joinL _)).regular _)

end Sweep

end MonicSource

end
end SharpPeriods.Alteration
