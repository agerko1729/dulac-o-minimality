module

public import PeriodGeometry.EulerOrder
public import PeriodKatz.NilChart

@[expose] public section

/-!
# Differential vanishing modulo auxiliary parameters

In a local parameter system, a differential ideal stable
in the tangent directions and vanishing at the center
is contained in the ideal of auxiliary parameters.
-/

noncomputable section

set_option autoImplicit false

open Set IsLocalRing

namespace SharpPeriods.Lattice.RingDerivative

variable {R : Type*} [CommRing R] {n : ℕ}
    (D : Fin n → RingDerivative R) (u : Fin n → R)

theorem radial_subset (h : Transverse D u) (S : Set (Fin n)) :
    MapsTo (radial D u).op (Ideal.span (u '' S)) (Ideal.span (u '' S)) := by
  let J := Ideal.span (u '' S)
  intro x hx
  change x ∈ Submodule.span R (u '' S) at hx
  change (radial D u).op x ∈ J
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    rw [radial_param D u h]
    exact Ideal.subset_span (mem_image_of_mem u hi)
  | zero => simp
  | add x y _ _ ih ih' => rw [map_add]; exact J.add_mem ih ih'
  | smul a x hx ih =>
    rw [smul_eq_mul,product]
    exact J.add_mem (J.mul_mem_left _ hx) (J.mul_mem_left _ ih)

theorem subset_approx (h : Transverse D u) (hn : ∀ k : ℕ, k ≠ 0 → IsUnit (k : R))
    (S : Set (Fin n)) (H : Ideal R) (hm : H ≤ parameters u)
    (hs : ∀ i ∉ S, MapsTo (D i).op H H) (k : ℕ) :
    H ≤ Ideal.span (u '' S) ⊔ parameters u ^ (k+1) := by
  let I := parameters u
  let J := Ideal.span (u '' S)
  let E := radial D u
  induction k with
  | zero => simpa using (hm.trans (le_sup_right : I ≤ J ⊔ I))
  | succ k ih =>
    intro x hx
    let M := J ⊔ I^(k+1+1)
    have hJ : J ≤ M := le_sup_left
    have hI : I^(k+1+1) ≤ M := le_sup_right
    have h₁ : E.op x ∈ M := by
      change (∑ i, u i * (D i).op x) ∈ M
      apply M.sum_mem
      intro i _
      by_cases he : i ∈ S
      · exact hJ (J.mul_mem_right _ (Ideal.subset_span (mem_image_of_mem u he)))
      obtain ⟨y,hy,z,hz,h'⟩ := Submodule.mem_sup.mp (ih (hs i he hx))
      rw [← h',mul_add]
      refine M.add_mem (hJ (J.mul_mem_left _ hy)) (hI ?_)
      rw [pow_succ']
      exact Ideal.mul_mem_mul (Ideal.subset_span (mem_range_self _)) hz
    have h₂ : E.op x - ((k+1:ℕ):R)*x ∈ M := by
      obtain ⟨y,hy,z,hz,h'⟩ := Submodule.mem_sup.mp (ih hx)
      rw [← h',map_add,mul_add,add_sub_add_comm]
      exact M.add_mem (hJ (J.sub_mem (radial_subset D u h S hy) (J.mul_mem_left _ hy)))
        (hI (grade D u h (k+1) hz))
    have hk := M.sub_mem h₁ h₂
    rw [sub_sub_cancel] at hk
    obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp (hn (k+1) (by omega))
    have hv := M.mul_mem_left a hk
    rwa [← mul_assoc,mul_comm a,ha,one_mul] at hv

variable [IsNoetherianRing R] [IsLocalRing R]

theorem subset_division (h : Transverse D u) (hn : ∀ k : ℕ, k ≠ 0 → IsUnit (k : R))
    (hu : parameters u ≠ ⊤) (S : Set (Fin n)) (H : Ideal R) (hm : H ≤ parameters u)
    (hs : ∀ i ∉ S, MapsTo (D i).op H H) :
    H ≤ Ideal.span (u '' S) := by
  let I := parameters u
  let J := Ideal.span (u '' S)
  let f := Ideal.Quotient.mk J
  intro x hx
  have hh : f x ∈ (⨅ k : ℕ, I^k • (⊤ : Submodule R (R ⧸ J))) := by
    rw [Submodule.mem_iInf]
    intro k
    cases k with
    | zero => rw [pow_zero,one_smul]; trivial
    | succ k =>
      obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (subset_approx D u h hn S H hm hs k hx)
      rw [← he,map_add,show f y = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hy,zero_add]
      have hv : z • (1 : R ⧸ J) ∈ I^(k+1) • (⊤ : Submodule R (R ⧸ J)) := Submodule.smul_mem_smul hz trivial
      rwa [Algebra.smul_def,mul_one] at hv
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing I hu,Submodule.mem_bot] at hh
  exact Ideal.Quotient.eq_zero_iff_mem.mp hh

end SharpPeriods.Lattice.RingDerivative

end

/-!
## The ambient chart and its rational germs

Forget the auxiliary constraints and use all polynomial
coordinates as parameters. Polynomials inject into this
ambient local ring. Restriction to the original chart
commutes with differentiation in its tangent directions.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Lattice
open SharpPeriods.HolomorphicGerm
open scoped Topology

namespace SharpPeriods.AlgebraicChart.Affine

variable {n a : ℕ} (A : Affine n a)

def full : Affine (n+a) 0 := ⟨A.eqs,A.domain,A.isOpen,A.nonsingular⟩

theorem full_part : A.full.part = A.domain := by
  ext x
  exact ⟨fun h => h.1,fun h => ⟨h,fun i => Fin.elim0 i⟩⟩

namespace Disc

variable {A} (D : A.Disc)

def ambient : A.full.Disc := (A.full.disc_exists (A.full_part.symm ▸ D.inside.1)).choose

theorem ambient_center : D.ambient.center = D.center :=
  (A.full.disc_exists (A.full_part.symm ▸ D.inside.1)).choose_spec

theorem ambient_injective : Function.Injective D.ambient.pol := by
  let E := D.ambient
  intro p q he
  by_contra hn
  apply Alteration.nonzero_poly (sub_ne_zero.mpr hn) E.center
  have hh : poly E.germ_analytic (p-q) = 0 :=
    congrArg Subtype.val (show E.pol (p-q) = 0 by rw [map_sub,he,sub_self])
  have hz : ∀ᶠ y in 𝓝 (0 : Space (n+a)), eval (E.lift y) (p-q) = 0 :=
    (germ_zero ((eval_analytic (p-q) _).comp E.germ_analytic)).mp hh
  have ht := (E.lift_near (fun x => eval x (p-q) = 0)).mp hz
  rw [A.full_part,nhdsWithin_eq_nhds.mpr (A.isOpen.mem_nhds E.inside.1)] at ht
  exact ht

def paramsDiff (i : Fin n) : RingDerivative D.Ring where
  op :=
    { toFun := fun x => D.num ((D.ρ:ℂ)⁻¹) * (D.params.diff (D.order i)).op x
      map_zero' := by simp
      map_add' := by intros; rw [map_add,mul_add] }
  product x y := by
    change _ * (D.params.diff (D.order i)).op (x*y) = _
    rw [(D.params.diff _).product]
    change _ = (_ * _) * y + x * (_ * _)
    ring

theorem paramsDiff_const (i : Fin n) (c : ℂ) : (D.paramsDiff i).op (D.num c) = 0 := by
  have h : (D.params.diff (D.order i)).op (D.num c) = 0 := by
    apply Subtype.ext
    change partialValue _ (D.num c).val = 0
    rw [num,scalar_eq,partial_constant]
  exact mul_eq_zero_of_right _ h

theorem paramsDiff_mark (i j : Fin n) : (D.paramsDiff i).op (D.marked j) = if i = j then 1 else 0 := by
  rw [D.marked_rule,map_add,D.paramsDiff_const,zero_add,(D.paramsDiff _).product,
    D.paramsDiff_const,zero_mul,zero_add]
  change D.num (D.ρ:ℂ) * (D.num ((D.ρ:ℂ)⁻¹) * (D.params.diff _).op (D.params.param _)) = _
  rw [← mul_assoc,← map_mul,mul_inv_cancel₀ D.scale_ne,map_one,one_mul,D.params.transverse]
  simp

theorem paramsDiff_eqs (i : Fin n) (j : Fin (n+a)) :
    (D.paramsDiff i).op (D.pol (A.eqs j)) = if i.castAdd a = j then 1 else 0 := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) j
  · change (D.paramsDiff i).op (D.marked t) = _
    rw [D.paramsDiff_mark]
    simp
  · have ht : i.castAdd a ≠ t.natAdd n := by intro h; have h' := congrArg Fin.val h; simp at h'; omega
    rw [D.auxiliary_zero,map_zero,ite_eq_right ht]

end Disc

end SharpPeriods.AlgebraicChart.Affine

end

/-!
## Polynomial numerators for parameter derivatives

Apply the adjugate to the Jacobian equation once, before
differentiating rational functions.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Lattice
open SharpPeriods.HolomorphicGerm

namespace SharpPeriods.AlgebraicChart.Affine

variable {n a : ℕ} (A : Affine n a)

def jacDen : CPoly (n+a) := (jacobian A.eqs).det

def jacNum (i : Fin (n+a)) (p : CPoly (n+a)) : CPoly (n+a) :=
  ∑ j, pderiv j p * (jacobian A.eqs).adjugate j i

namespace Disc

variable {A} (D : A.Disc)

theorem jacDen_unit : IsUnit (D.pol A.jacDen) := by
  rw [jacDen,RingHom.map_det]
  exact unit_matrix D.germ_analytic _ D.center_jacobian

theorem paramsDiff_jac (i : Fin n) (p : CPoly (n+a)) :
    D.pol A.jacDen * (D.paramsDiff i).op (D.pol p) = D.pol (A.jacNum (i.castAdd a) p) := by
  let J := (jacobian A.eqs).map D.pol
  let d := D.paramsDiff i
  let v := fun k => d.op (D.pol (X k))
  have h (q : CPoly (n+a)) := d.chain D.pol (D.paramsDiff_const i) q
  have he : J *ᵥ v = Pi.single (i.castAdd a) 1 := by
    funext j
    change (∑ k, D.pol (pderiv k (A.eqs j)) * d.op (D.pol (X k))) = _
    rw [← h,D.paramsDiff_eqs]
    simp [Pi.single_apply,eq_comm]
  have ht := congrArg (fun u => J.adjugate *ᵥ u) he
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_single_one] at ht
  have hv (j) : D.pol A.jacDen * v j = D.pol ((jacobian A.eqs).adjugate j (i.castAdd a)) := by
    rw [jacDen,RingHom.map_det,show D.pol ((jacobian A.eqs).adjugate j _) = _ from
      congrArg (fun Q : Matrix (Fin (n+a)) (Fin (n+a)) D.Ring => Q j (i.castAdd a))
        (D.pol.map_adjugate (jacobian A.eqs))]
    exact congrFun ht j
  rw [h,jacNum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,← hv,mul_left_comm]

end Disc

end SharpPeriods.AlgebraicChart.Affine

end

/-!
## Equations of the smooth germ

Work in the local ring of the ambient chart. Derivatives
in the unconstrained directions preserve the extended
kernel of restriction. Its elements therefore belong
to the ideal of the auxiliary equations.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Lattice
open SharpPeriods.HolomorphicGerm

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a : ℕ} {A : Affine n a} (D : A.Disc)

def kernelIdeal := Ideal.span (D.ambient.pol '' {p | D.pol p = 0})

theorem kernel_poly {p} (h : D.pol p = 0) : D.ambient.pol p ∈ D.kernelIdeal :=
  Ideal.subset_span (mem_image_of_mem _ h)

theorem kernel_vanish : D.kernelIdeal ≤ IsLocalRing.maximalIdeal D.ambient.Ring := by
  apply Ideal.span_le.mpr
  rintro _ ⟨p,hp,rfl⟩
  apply (local_maximal _ _).mpr
  rw [pol_value,D.ambient_center,← D.pol_value,hp,map_zero]

theorem kernel_tangent (i : Fin n) : MapsTo (D.ambient.paramsDiff (i.castAdd a)).op D.kernelIdeal D.kernelIdeal := by
  let E := D.ambient
  let T := E.paramsDiff (i.castAdd a)
  let I := D.kernelIdeal
  intro x hx
  change T.op x ∈ I
  change x ∈ Submodule.span E.Ring (E.pol '' {p | D.pol p = 0}) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p,hp,rfl⟩ := hx
    have h : D.pol (A.jacNum (i.castAdd a) p) = 0 := by rw [← D.paramsDiff_jac,hp,map_zero,mul_zero]
    have h' : E.pol A.full.jacDen * T.op (E.pol p) ∈ I := by
      rw [E.paramsDiff_jac]
      exact D.kernel_poly h
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp E.jacDen_unit
    have ht := I.mul_mem_left v h'
    rwa [← mul_assoc,mul_comm v,hv,one_mul] at ht
  | zero => simp
  | add _ _ _ _ ih ih' => rw [map_add]; exact I.add_mem ih ih'
  | smul c x hx ih =>
    rw [smul_eq_mul,T.product]
    exact I.add_mem (I.mul_mem_left _ hx) (I.mul_mem_left _ ih)

def ambientParam (i : Fin (n+a)) := delta D.ambient.germ_analytic (A.eqs i)

theorem ambient_maximal :
    RingDerivative.parameters D.ambientParam = IsLocalRing.maximalIdeal D.ambient.Ring := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply (local_maximal _ _).mpr
    rw [ambientParam,delta,map_sub,value_poly,value_scalar,sub_self]
  · exact parameters_generate _ _ D.ambient.center_jacobian
      (fun i => Ideal.subset_span (mem_range_self i))

theorem ambient_transverse : RingDerivative.Transverse D.ambient.paramsDiff D.ambientParam := by
  intro i j
  let E := D.ambient
  change (E.paramsDiff i).op (E.marked j - E.num _) = _
  rw [map_sub,paramsDiff_mark,paramsDiff_const,sub_zero]

theorem auxiliary_member {p} (h : D.pol p = 0) :
    D.ambient.pol p ∈ Ideal.span (range (fun j : Fin a => D.ambient.pol (A.eqs (j.natAdd n)))) := by
  let S := range (fun j : Fin a => j.natAdd n)
  let E := D.ambient
  have hS : D.ambientParam '' S ⊆ range (fun j : Fin a => E.pol (A.eqs (j.natAdd n))) := by
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    refine ⟨j,?_⟩
    rw [ambientParam,delta,lift_zero,ambient_center,show eval D.center _ = 0 from D.inside.2 j,map_zero,sub_zero]
    rfl
  apply Ideal.span_mono hS
  apply RingDerivative.subset_division E.paramsDiff D.ambientParam D.ambient_transverse (nat_unit _)
    (by rw [D.ambient_maximal]; exact Ideal.IsPrime.ne_top') S D.kernelIdeal
    (by rw [D.ambient_maximal]; exact D.kernel_vanish) _ (D.kernel_poly h)
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact fun _ => D.kernel_tangent j
  · exact fun hj => (hj (mem_range_self _)).elim

end SharpPeriods.AlgebraicChart.Affine.Disc