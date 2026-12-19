module

public import PeriodSplit.Specialize

@[expose] public section

/-!
# A transcendental element survives as a polynomial variable
-/

namespace SharpPeriods.Split

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Elements fixed by residual Frobenius
-/

section FrobFix

open Arithmetic

variable {K L : Type} [Field K] [Field L] {A B : Subring K}

def Fixed (B : Subring K) (z : B) :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (F : Type) [Field F] (g : B →+* F), (p:F)=0 → (g z)^p = g z

def Local (z : K) := ∃ (B : Subring K) (v : B), Generated B ∧ v.val = z ∧ Fixed B v

theorem Fixed.local {z : B} (h : Fixed B z) (hb : Generated B) : Local z.val := ⟨B,z,hb,rfl,h⟩

theorem Fixed.map {C : Subring L} {z : B} (h : Fixed B z) (f : B →+* C) : Fixed C (f z) :=
  h.mono fun _ hp hpr F _ g hz => hp hpr F (g.comp f) hz

theorem Fixed.add {a b : B} (ha : Fixed B a) (hb : Fixed B b) : Fixed B (a+b) := by
  filter_upwards [ha,hb] with p ha hb hp F _ g hz
  rw [map_add,(Commute.all _ _).add_pow_prime_eq hp,hz,ha hp F g hz,hb hp F g hz]
  simp

theorem Fixed.mul {a b : B} (ha : Fixed B a) (hb : Fixed B b) : Fixed B (a*b) := by
  filter_upwards [ha,hb] with p ha hb hp F _ g hz
  rw [map_mul,mul_pow,ha hp F g hz,hb hp F g hz]

theorem Fixed.neg {a : B} (ha : Fixed B a) : Fixed B (-a) := by
  filter_upwards [ha,eventually_gt_atTop 2] with p ha hb hp F _ g hz
  rw [map_neg,(hp.odd_of_ne_two (by omega)).neg_pow,ha hp F g hz]

theorem Fixed.inv {a b : B} (ha : Fixed B a) (hab : a*b=1) : Fixed B b := by
  filter_upwards [ha] with p ha hp F _ g hz
  have hh : g a*g b = 1 := by rw [← map_mul,hab,map_one]
  rw [eq_inv_of_mul_eq_one_right hh,inv_pow,ha hp F g hz]

theorem generate_sup (ha : Generated A) (hb : Generated B) : Generated (A ⊔ B) := by
  obtain ⟨s,rfl⟩ := ha
  obtain ⟨t,rfl⟩ := hb
  rw [← Subring.closure_union]
  exact .of_finite (s.finite_toSet.union t.finite_toSet)

def oneRing (x : K) := Subring.closure ({x}:Set K)

theorem generated_one (x : K) : Generated (oneRing x) := .of_finite (finite_singleton x)

def elem (x : K) : oneRing x := ⟨x,Subring.subset_closure (mem_singleton _)⟩

def RationalField (K : Type) [Field K] : Subfield K where
  carrier := {x | Local x}
  zero_mem' := ⟨oneRing 0,0,generated_one 0,rfl,.of_forall fun _ hp _ _ _ _ => by simp [hp.ne_zero]⟩
  one_mem' := ⟨oneRing 1,1,generated_one 1,rfl,.of_forall fun _ _ _ _ _ _ => by simp⟩
  add_mem' := by
    rintro _ _ ⟨A,z,hA,rfl,hz⟩ ⟨B,w,hB,rfl,hw⟩
    let f := Subring.inclusion (show A ≤ A ⊔ B from le_sup_left)
    let g := Subring.inclusion (show B ≤ A ⊔ B from le_sup_right)
    exact ((hz.map f).add (hw.map g)).local (generate_sup hA hB)
  mul_mem' := by
    rintro _ _ ⟨A,z,hA,rfl,hz⟩ ⟨B,w,hB,rfl,hw⟩
    let f := Subring.inclusion (show A ≤ A ⊔ B from le_sup_left)
    let g := Subring.inclusion (show B ≤ A ⊔ B from le_sup_right)
    exact ((hz.map f).mul (hw.map g)).local (generate_sup hA hB)
  neg_mem' := by
    rintro _ ⟨A,z,hA,rfl,hz⟩
    exact hz.neg.local hA
  inv_mem' := by
    rintro _ ⟨A,z,hA,rfl,hz⟩
    by_cases he : z.val = 0
    · have h : z.val⁻¹ = z.val := by rw [he,inv_zero]
      rw [h]; exact hz.local hA
    let B := oneRing z.val⁻¹
    let f := Subring.inclusion (show A ≤ A ⊔ B from le_sup_left)
    let g := Subring.inclusion (show B ≤ A ⊔ B from le_sup_right)
    have h : f z*g (elem z.val⁻¹)=1 := Subtype.ext (mul_inv_cancel₀ he)
    exact ((hz.map f).inv h).local (generate_sup hA (generated_one _))

end FrobFix

/-!
## Residual Frobenius identities descend under field extensions
-/

section FixedCover

open Arithmetic

variable {K L R : Type} [Field K] [Field L] [CommRing R] [IsNoetherianRing R] {B : Subring K}

theorem Fixed.restrict (hg : Generated B) (f : R →+* B) (hi : Function.Injective f) {x : R}
    (h : Fixed B (f x)) : ∃ a : R, a ≠ 0 ∧
      ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (F : Type) [Field F] (g : R →+* F), (p:F)=0 → g a ≠ 0 → (g x)^p = g x := by
  obtain ⟨a,ha,hle⟩ := lift_specializations f hi (finite_pres f hg) one_ne_zero
  refine ⟨a,ha,?_⟩
  filter_upwards [h] with p hp hpr F _ g hz h'
  obtain ⟨E,he,t,_,ht⟩ := hle F g h'
  have he' : (p:E)=0 := by simpa only [map_natCast] using (ht p).mpr (by rwa [map_natCast])
  have hu : t (f (x^p-x)) = 0 := by
    simp only [map_sub,map_pow,hp hpr E t he',sub_self]
  simpa only [map_sub,map_pow,sub_eq_zero] using (ht _).mp hu

theorem remove_open {A : Subring L} (hA : Generated A) {x a : A} (hne : a ≠ 0)
    (hf : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (F : Type) [Field F] (g : A →+* F),
      (p:F)=0 → g a ≠ 0 → (g x)^p = g x) : Local x.val := by
  let D := oneRing a.val⁻¹
  let u := Subring.inclusion (show A ≤ A ⊔ D from le_sup_left)
  let v := Subring.inclusion (show D ≤ A ⊔ D from le_sup_right)
  have ha' : a.val ≠ 0 := fun hh => hne (Subtype.ext hh)
  have hv : u a * v (elem a.val⁻¹) = 1 := Subtype.ext (mul_inv_cancel₀ ha')
  refine ⟨A ⊔ D,u x,generate_sup hA (generated_one _),rfl,?_⟩
  filter_upwards [hf] with p hp hpr F _ g hh
  apply hp hpr F (g.comp u) hh
  intro hbad
  have hc := congrArg g hv
  change g (u a) = 0 at hbad
  rw [map_mul,hbad,zero_mul,map_one] at hc
  exact zero_ne_one hc

theorem Local.pull (f : L →+* K) {x : L} (h : Local (f x)) : Local x := by
  obtain ⟨B,z,hB,he,hz⟩ := h
  let A := oneRing x
  have hA := generated_one x
  have : IsNoetherianRing A := hA.noetherian
  have ha : A ≤ B.comap f := Subring.closure_le.mpr (singleton_subset_iff.mpr (by
    change f x ∈ B
    rw [← he]; exact z.property))
  let j := (f.comp A.subtype).codRestrict B (fun y => ha y.property)
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))
  have h₀ : Fixed B (j (elem x)) := by rwa [show j (elem x) = z from Subtype.ext he.symm]
  obtain ⟨a,hne,hf⟩ := Fixed.restrict hB j hj h₀
  exact remove_open hA hne hf

theorem Local.push (f : K →+* L) {x : K} (h : Local x) : Local (f x) := by
  obtain ⟨B,z,hB,rfl,hz⟩ := h
  have hd : Generated (B.map f) := by
    obtain ⟨s,rfl⟩ := hB
    rw [RingHom.map_closure]
    exact .of_finite (s.finite_toSet.image f)
  let j := (f.comp B.subtype).codRestrict (B.map f) (fun x => ⟨x.val,x.property,rfl⟩)
  exact (hz.map j).local hd

end FixedCover

/-!
## A transcendental element survives as a polynomial variable
-/

section FrobPoly

variable {K : Type} [Field K] [CharZero K] {x : K}

open Polynomial

theorem poly_mod {q : Polynomial ℤ} (hq : q ≠ 0) {p : ℕ} (hp : q.leadingCoeff.natAbs < p) :
    q.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  have he := congrArg (fun Q : Polynomial (ZMod p) => Q.coeff q.natDegree) h
  rw [coeff_map,coeff_zero] at he
  exact mod_nonzero (leadingCoeff_ne_zero.mpr hq) hp he

theorem polynomial_obstruction {q : Polynomial ℤ} (hq : q ≠ 0) {p : ℕ} (hp : p.Prime)
    (hs : q.leadingCoeff.natAbs < p) :
    ∃ (F : Type) (_ : Field F) (g : Polynomial ℤ →+* F), (p:F)=0 ∧ g q ≠ 0 ∧ (g X)^p ≠ g X := by
  have : Fact p.Prime := ⟨hp⟩
  let R := Polynomial (ZMod p)
  let F := FractionRing R
  let f := algebraMap R F
  let g := f.comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have ha : g q ≠ 0 := (map_ne_zero_iff f hf).mpr (poly_mod hq hs)
  have hz : (p:F)=0 := by
    have he : (p:R) = 0 := CharP.cast_eq_zero _ _
    rw [← map_natCast f,he,map_zero]
  have hX : g X = f X := congrArg f (map_X _)
  refine ⟨F,inferInstance,g,hz,ha,fun h => ?_⟩
  rw [hX,← map_pow] at h
  have he : (X : Polynomial (ZMod p))^p = X := hf h
  exact hp.ne_one ((natDegree_X_pow p).symm.trans ((congrArg natDegree he).trans natDegree_X))

theorem Local.algebraic (h : Local x) : IsIntegral ℚ x := by
  by_contra hh
  obtain ⟨B,z,hB,rfl,hz⟩ := h
  have ht : Transcendental ℤ z := by
    intro ha
    have he : IsAlgebraic ℤ (z:K) := ha.algHom B.subtype.toIntAlgHom
    obtain ⟨q,hq,he⟩ := he
    have hk : IsAlgebraic ℚ (z:K) := ⟨q.map (algebraMap ℤ ℚ),
      (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hq,by rwa [aeval_map_algebraMap]⟩
    exact hh hk.isIntegral
  let f := (aeval z : Polynomial ℤ →ₐ[ℤ] B).toRingHom
  have he : Fixed B (f X) := by simpa [f] using hz
  obtain ⟨q,hq,hf⟩ := Fixed.restrict hB f (transcendental_iff_injective.mp ht) he
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (N+q.leadingCoeff.natAbs+1)
  obtain ⟨F,hF,g,he,hn,h₀⟩ := polynomial_obstruction hq hp' (by omega)
  exact h₀ (hN p (by omega) hp' F g he hn)

end FrobPoly

end
end SharpPeriods.Split
