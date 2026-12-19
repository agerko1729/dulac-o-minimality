module

public import PeriodGeometry.GermLocalization

@[expose] public section

/-!
# The parameter ideal of an invertible polynomial map

A divided difference matrix, whose value at the origin
is the Jacobian, carries the ambient coordinate differences
to the new differences. Invert it in the affine local ring.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.AlgebraicChart
open SharpPeriods.Lattice

namespace SharpPeriods.HolomorphicGerm

variable {n m : ℕ} {Y : Space n → Space m} (h : AnalyticAt ℂ Y 0)

def delta (p : CPoly m) := polynomial h p - scalar h (eval (Y 0) p)

theorem delta_add (p q : CPoly m) : delta h (p+q) = delta h p + delta h q := by
  simp only [delta,(polynomial h).map_add,(scalar h).map_add,(eval (Y 0)).map_add,add_sub_add_comm]

theorem delta_mul (p q : CPoly m) :
    delta h (p*q) = delta h p * polynomial h q + scalar h (eval (Y 0) p)*delta h q := by
  simp only [delta,map_mul]
  ring

theorem divided_difference (p : CPoly m) :
    ∃ b : Fin m → Local h, (∀ j, value h (b j) = eval (Y 0) (pderiv j p)) ∧
      ∑ j, b j * delta h (X j) = delta h p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,fun _ => by simp,?_⟩
    simp [delta,scalar]
  | add p q hp hq =>
    obtain ⟨b,hb,hb'⟩ := hp
    obtain ⟨c,hc,hc'⟩ := hq
    refine ⟨b+c,fun _ => by simp only [Pi.add_apply,(value h).map_add,map_add,hb,hc],?_⟩
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,hb',hc',delta_add]
  | mul_X p i hp =>
    obtain ⟨b,hb,hb'⟩ := hp
    let a := scalar h (eval (Y 0) p)
    refine ⟨fun j => polynomial h (X i) * b j + if j = i then a else 0,?_,?_⟩
    · intro j
      rw [(value h).map_add]
      by_cases he : j = i
      · subst j; simp [hb,a,mul_comm,add_comm]
      · simp [hb,he,pderiv_X_of_ne (Ne.symm he),mul_comm]
    · simp only [add_mul,mul_assoc,ite_mul,zero_mul,Finset.sum_add_distrib,← Finset.mul_sum,
        Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,hb',delta_mul]
      rw [mul_comm (polynomial h _)]

theorem maximal_le {I : Ideal (Local h)} (hI : ∀ j, delta h (X j) ∈ I) :
    IsLocalRing.maximalIdeal (Local h) ≤ I := by
  intro x hx
  obtain ⟨p,q,hq,he⟩ := x.property
  have h' : polynomial h p = polynomial h q * x := Subtype.ext he
  have hz : eval (Y 0) p = 0 := by
    rw [← value_poly h,h',map_mul,(local_maximal h x).mp hx,mul_zero]
  obtain ⟨b,_,hb⟩ := divided_difference h p
  rw [delta,hz,map_zero,sub_zero,h'] at hb
  have hm : polynomial h q * x ∈ I := hb ▸ I.sum_mem (fun j _ => I.mul_mem_left _ (hI j))
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (den_unit h ⟨q,hq⟩)
  have ht := I.mul_mem_left v hm
  rwa [← mul_assoc,mul_comm v,hv,one_mul] at ht

theorem unit_matrix {d : ℕ} (M : Matrix (Fin d) (Fin d) (Local h))
    (hM : IsUnit (M.map (value h))) : IsUnit M.det := by
  rw [local_unit,RingHom.map_det]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hM).ne_zero

variable (Q : Fin m → CPoly m) (hQ : IsUnit (matrix Q (Y 0)))

include hQ in
theorem parameters_generate {I : Ideal (Local h)} (hI : ∀ j, delta h (Q j) ∈ I) :
    IsLocalRing.maximalIdeal (Local h) ≤ I := by
  choose b hb he using fun i => divided_difference h (Q i)
  let M : Matrix (Fin m) (Fin m) (Local h) := b
  have hu := unit_matrix h M (show IsUnit (M.map (value h)) by
    rw [show M.map (value h) = matrix Q (Y 0) from funext fun i => funext (hb i)]
    exact hQ)
  have h' : M *ᵥ (fun j => delta h (X j)) = fun j => delta h (Q j) := funext he
  have ht := congrArg (fun v => M⁻¹ *ᵥ v) h'
  rw [mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec] at ht
  apply maximal_le h
  intro j
  rw [congrFun ht j,mulVec,dotProduct]
  exact I.sum_mem fun k _ => I.mul_mem_left _ (hI k)

end SharpPeriods.HolomorphicGerm

end

/-!
## Logarithmic and ordinary derivatives in an affine local ring

When the coordinate system has invertible Jacobian, a
derivation on germs preserving the parameters preserves
every element of the local ring, including its fractions.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.AlgebraicChart
open SharpPeriods.Lattice

namespace SharpPeriods.HolomorphicGerm

variable {n m : ℕ} {Y : Space n → Space m} (h : AnalyticAt ℂ Y 0) (i : Fin n)

theorem chain_rule (p : CPoly m) :
    (derivative i).op (poly h p) = ∑ j, poly h (pderiv j p) * (derivative i).op (poly h (X j)) := by
  let D := derivative i
  have hc (c) : D.op (poly h (C c)) = 0 := by
    rw [show poly h (C c) = constant c from scalar_eq h c]
    exact partial_constant i c
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hc c
  | add p q hp hq => simp only [map_add,add_mul,Finset.sum_add_distrib,hp,hq]
  | mul_X p k hp =>
    have he : ∑ j, poly h (pderiv j (X k)) * D.op (poly h (X j)) = D.op (poly h (X k)) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [pderiv_X_of_ne hj.symm]
      · simp
    simp only [map_mul,(derivative i).product,hp,pderiv_mul,map_add]
    rw [← he,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem local_preserved
    (hx : ∀ j, (derivative i).op (poly h (X j)) ∈ affine h) (x : Local h) :
    partialValue i x.val ∈ affine h := by
  let D := derivative i
  have hp (p : CPoly m) : D.op (poly h p) ∈ affine h := by
    rw [chain_rule]
    exact (affine h).sum_mem fun j _ => (affine h).mul_mem (polynomial h _).property (hx j)
  obtain ⟨p,q,hq,he⟩ := x.property
  have he' := congrArg D.op he
  rw [D.product] at he'
  have ht : poly h q * D.op x.val ∈ affine h := by
    rw [eq_sub_of_add_eq' he'.symm]
    exact (affine h).sub_mem (hp p) ((affine h).mul_mem (hp q) x.2)
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (den_unit h ⟨q,hq⟩)
  have hv' : poly h q * v.val = 1 := congrArg Subtype.val hv
  have hh := (affine h).mul_mem v.2 ht
  rwa [← mul_assoc,mul_comm v.val,hv',one_mul] at hh

theorem closed_of_jac (Q : Fin m → CPoly m) (hQ : IsUnit (matrix Q (Y 0)))
    (hp : ∀ j, (derivative i).op (poly h (Q j)) ∈ affine h) (x : Local h) :
    partialValue i x.val ∈ affine h := by
  let M : Matrix (Fin m) (Fin m) (Local h) := fun a b => polynomial h (pderiv b (Q a))
  let g := (affine h).subtype
  have hu := unit_matrix h M (show IsUnit (M.map (value h)) from hQ)
  let y := fun j => (derivative i).op (poly h (X j))
  let z := fun j => (derivative i).op (poly h (Q j))
  have he : M.map g *ᵥ y = z := funext fun j => (chain_rule h i (Q j)).symm
  have he' := congrArg (fun v => (M⁻¹).map g *ᵥ v) he
  rw [mulVec_mulVec,← Matrix.map_mul,nonsing_inv_mul M hu,Matrix.map_one _ (map_zero g) (map_one g),one_mulVec] at he'
  apply local_preserved h i _ x
  intro j
  change y j ∈ affine h
  rw [he']
  exact (affine h).sum_mem fun k _ => (affine h).mul_mem (M⁻¹ j k).property (hp k)

end SharpPeriods.HolomorphicGerm