module

public import PeriodKatz.PuncturedModel
public import PeriodGeometry.PullPrime

@[expose] public section

/-!
# Arithmetic models of nonsingular polynomial coordinates

Include polynomial values and invert finitely many
units. If the Jacobian is invertible, a derivation
preserving the parameters preserves the model.
This works before and after inverting the marked
parameter.
-/

noncomputable section

set_option autoImplicit false

open Set Function Matrix MvPolynomial SharpPeriods.Lattice

namespace SharpPeriods.Arithmetic

variable {C K R : Type*} [CommRing C] [Field K] [CommRing R] {m : ℕ}
    (f : MvPolynomial (Fin m) C →+* K)

def InvClosed (A B : Subring K) := ∀ x ∈ B, ∀ y ∈ A, x*y = 1 → y ∈ B

def SpanInv (A : Subring K) := ∀ B : Subring K, (∀ p, f p ∈ B) → InvClosed A B → A ≤ B

theorem SpanInv.away {A : Subring K} (ha : SpanInv f A) (t : A) (ht : (t:K) ≠ 0) :
    SpanInv f (away A t) := by
  intro B hb hi
  have h := ha B hb (fun x hx y hy he => hi x hx y (into_away A t hy) he)
  exact away_le A t ht h (hi t (h t.2) _ (inv_away A t ht) (mul_inv_cancel₀ ht))

def polyRing (u : Set K) := Subring.closure (range f ∪ Inv.inv '' u)

theorem polyRing_poly (u : Set K) (p : MvPolynomial (Fin m) C) : f p ∈ polyRing f u :=
  Subring.subset_closure (Or.inl (mem_range_self _))

theorem polyRing_inv {u : Set K} {x : K} (h : x ∈ u) : x⁻¹ ∈ polyRing f u :=
  Subring.subset_closure (Or.inr ⟨x,h,rfl⟩)

theorem polyRing_min {u : Set K} {B : Subring K} (hb : ∀ p, f p ∈ B) (hi : ∀ x ∈ u, x⁻¹ ∈ B) :
    polyRing f u ≤ B := by
  apply Subring.closure_le.mpr
  rintro x (⟨p,rfl⟩|⟨y,hy,rfl⟩)
  · exact hb p
  · exact hi y hy

theorem polyRing_spans {u : Set K} (hu : u ⊆ range f) : SpanInv f (polyRing f u) := by
  intro B hb hi
  refine polyRing_min f hb (fun x hx => ?_)
  by_cases he : x = 0
  · rw [he,_root_.inv_zero]; exact B.zero_mem
  obtain ⟨p,hp⟩ := hu hx
  exact hi x (hp ▸ hb p) _ (polyRing_inv f hx) (mul_inv_cancel₀ he)

theorem polyRing_fg {u : Set K} (hu : u.Finite) {c : Set C} (hc : c.Finite) (hg : Subring.closure c = ⊤) :
    Generated (polyRing f u) := by
  let e := f.comp MvPolynomial.C
  let s := e '' c ∪ range (fun j => f (X j)) ∪ Inv.inv '' u
  have hs : s.Finite := ((hc.image _).union (finite_range _)).union (hu.image _)
  let A := Subring.closure s
  have he : ⊤ ≤ A.comap e := by
    rw [← hg,Subring.closure_le]
    exact fun x hx => Subring.subset_closure (Or.inl (Or.inl ⟨x,hx,rfl⟩))
  have hm : polyRing f u = A := by
    refine le_antisymm (polyRing_min f ?_ ?_) ?_
    · exact eval_inside f A (fun k => he (show k ∈ ⊤ from trivial))
        (fun j => Subring.subset_closure (Or.inl (Or.inr (mem_range_self _))))
    · exact fun x hx => Subring.subset_closure (Or.inr ⟨x,hx,rfl⟩)
    refine Subring.closure_le.mpr ?_
    rintro x ((⟨y,_,rfl⟩|⟨j,rfl⟩)|⟨z,hz,rfl⟩)
    · exact polyRing_poly f u _
    · exact polyRing_poly f u _
    · exact polyRing_inv f hz
  rw [hm]
  exact Generated.of_finite hs

def jacobian (g : MvPolynomial (Fin m) C →+* R) (q : Fin m → MvPolynomial (Fin m) C) :
    Matrix (Fin m) (Fin m) R := fun i j => g (pderiv j (q i))

structure Model (D : RingDerivative K) (A : Subring K) where
  m : ℕ
  value : MvPolynomial (Fin m) C →+* K
  polys : ∀ p, value p ∈ A
  spans : SpanInv value A
  constants : ∀ c, D.op (value (MvPolynomial.C c)) = 0
  q : Fin m → MvPolynomial (Fin m) C
  unit : IsUnit (jacobian (value.codRestrict A polys) q).det
  euler : ∀ j, D.op (value (q j)) = 0 ∨ D.op (value (q j)) = value (q j)

def modelJac {D : RingDerivative K} {A : Subring K} (M : Model (C := C) D A) :=
  jacobian (M.value.codRestrict A M.polys) M.q

namespace Model

variable {D : RingDerivative K} {A : Subring K} (M : Model (C := C) D A)

theorem tangent (j : Fin M.m) : D.op (M.value (M.q j)) ∈ A := by
  rcases M.euler j with hj | hj <;> rw [hj]
  · exact A.zero_mem
  · exact M.polys _

def g := M.value.codRestrict A M.polys

def lift (B : Subring K) (h : A ≤ B) (hg : SpanInv M.value B) : Model (C := C) D B where
  m := M.m
  value := M.value
  polys p := h (M.polys p)
  spans := hg
  constants := M.constants
  q := M.q
  unit := by
    let f := Subring.inclusion h
    have he := M.unit.map f
    rw [RingHom.map_det] at he
    exact he
  euler := M.euler

def puncture (t : A) (ht : (t:K) ≠ 0) :=
  M.lift (away A t) (into_away A t) (SpanInv.away M.value M.spans t ht)

theorem raw (j : Fin M.m) : D.op (M.value (X j)) ∈ A := by
  let J := modelJac M
  let y := fun j => D.op (M.value (X j))
  let z := fun i => D.op (M.value (M.q i))
  have he : J.map A.subtype *ᵥ y = z := funext fun k => (D.chain M.value M.constants (M.q k)).symm
  have hh := congrArg (fun v => (J⁻¹).map A.subtype *ᵥ v) he
  rw [mulVec_mulVec,← Matrix.map_mul,nonsing_inv_mul J M.unit,Matrix.map_one _ (map_zero _) (map_one _),one_mulVec] at hh
  change y j ∈ A
  rw [hh,mulVec,dotProduct]
  exact A.sum_mem fun k _ => A.mul_mem (J⁻¹ j k).2 (M.tangent k)

def preserving (D : RingDerivative K) (A : Subring K) : Subring K where
  carrier := {x | x ∈ A ∧ D.op x ∈ A}
  zero_mem' := ⟨A.zero_mem,by rw [map_zero]; exact A.zero_mem⟩
  one_mem' := ⟨A.one_mem,by rw [D.one]; exact A.zero_mem⟩
  neg_mem' hx := ⟨A.neg_mem hx.1,by rw [map_neg]; exact A.neg_mem hx.2⟩
  add_mem' hx hy := ⟨A.add_mem hx.1 hy.1,by rw [map_add]; exact A.add_mem hx.2 hy.2⟩
  mul_mem' hx hy :=
    ⟨A.mul_mem hx.1 hy.1,by rw [D.product]; exact A.add_mem (A.mul_mem hx.2 hy.1) (A.mul_mem hx.1 hy.2)⟩

include M in
theorem stable : MapsTo D.op A A := by
  have h : A ≤ preserving D A := by
    apply M.spans
    · exact eval_inside M.value _ (fun c => ⟨M.polys _,by rw [M.constants]; exact A.zero_mem⟩)
        (fun j => ⟨M.polys _,M.raw j⟩)
    intro x hx y hy he
    exact ⟨hy,by rw [D.inverse he]; exact A.neg_mem (A.mul_mem (A.mul_mem hy hy) hx.2)⟩
  exact fun _ hx => (h hx).2

end Model

end SharpPeriods.Arithmetic

end

/-!
## The Euler derivation repeats modulo a prime

The difference of its prime iterate and itself
is a derivation which kills the parameters.
Multiplication by the nonsingular Jacobian forces
it to kill all coordinates, hence the whole model.
-/

noncomputable section

set_option autoImplicit false

open Set Function Matrix MvPolynomial SharpPeriods.Lattice

namespace SharpPeriods.Arithmetic.Model

variable {C K R : Type*} [CommRing C] [Field K] [CommRing R]
    {D : RingDerivative K} {A : Subring K} (M : Model (C := C) D A)

theorem kills (f : A →+* R) (U : RingDerivative R)
    (hc : ∀ c, U.op (f (M.g (MvPolynomial.C c))) = 0)
    (hq : ∀ i, U.op (f (M.g (M.q i))) = 0) (x : A) : U.op (f x) = 0 := by
  let g := f.comp M.g
  let J := modelJac M
  let v := fun j => U.op (g (X j))
  have hj : J.map f *ᵥ v = 0 := funext fun i => (U.chain g hc (M.q i)).symm.trans (hq i)
  have he := congrArg (fun w => (J⁻¹).map f *ᵥ w) hj
  rw [mulVec_mulVec,← Matrix.map_mul,nonsing_inv_mul J M.unit,Matrix.map_one _ (map_zero _) (map_one _),one_mulVec,mulVec_zero] at he
  let L := U.fixed.comap f
  have hpoly (q) : M.g q ∈ L := eval_inside M.g L hc (congrFun he) q
  have hs : A ≤ L.map A.subtype := by
    refine M.spans _ (fun p => ⟨M.g p,hpoly p,rfl⟩) ?_
    rintro a ⟨u,hu,rfl⟩ b hb he
    let y : A := ⟨b,hb⟩
    have hy : f u * f y = 1 := by rw [← map_mul,show u*y = 1 from Subtype.ext he,map_one]
    exact ⟨y,U.fixed_inv hu hy,rfl⟩
  obtain ⟨u,hu,he⟩ := hs x.2
  rw [show u = x from Subtype.ext he] at hu
  exact hu

theorem periodic {p : ℕ} (hp : p.Prime) : RowEquation.Periodic (D.restrict A M.stable) p := by
  let Y := D.restrict A M.stable
  let E := Y.modPrime p
  let U := E.defect hp (cast_zero A p)
  let f := residue A p
  have ht (a : A) (he : Y.op a = 0 ∨ Y.op a = a) : U.op (f a) = 0 := by
    have hs : E.op (E.op (f a)) = E.op (f a) := by
      rcases he with h | h <;> rw [Y.modPrime_map,h]
      · rw [map_zero,map_zero]
      exact Y.modPrime_map p a |>.trans (congrArg f h)
    have hk (k) : E.op^[k+1] (f a) = E.op (f a) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply',ih,hs]
    have hq := hk (p-1)
    rw [Nat.sub_add_cancel hp.pos] at hq
    rw [show U.op (f a) = _ from E.defect_apply ..,hq,sub_self]
  have hu (x) : U.op (f x) = 0 := by
    refine M.kills f U (fun c => ht _ (.inl (Subtype.ext (M.constants c)))) (fun i => ?_) x
    refine ht _ ?_
    rcases M.euler i with hi | hi
    · exact .inl (Subtype.ext hi)
    · exact .inr (Subtype.ext hi)
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact sub_eq_zero.mp ((E.defect_apply hp _ _).symm.trans (hu a))

end SharpPeriods.Arithmetic.Model