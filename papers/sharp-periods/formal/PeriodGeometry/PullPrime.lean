module

public import PeriodGeometry.NilModel
public import PeriodGeometry.PrimeChain
public import PeriodGeometry.Reduction

@[expose] public section

/-!
# Differential equations over subrings and prime quotients

A matrix and a scalar derivation define an additive
operator on rows. Its iterates and prime curvature
commute with specializations respecting the scalar
derivation and the matrix.
-/

noncomputable section

set_option autoImplicit false

open Set Function Matrix SharpPeriods.Lattice

namespace SharpPeriods.Arithmetic

variable {R S K ι : Type*} [CommRing R] [CommRing S] [Field K] {r : ℕ}

structure RowEquation (R : Type*) [CommRing R] (r : ℕ) where
  E : RingDerivative R
  A : Matrix (Fin r) (Fin r) R

namespace RowEquation

variable (X : RowEquation R r)

def row : (Fin r → R) →+ (Fin r → R) where
  toFun x := X.E.op ∘ x + x ᵥ* X.A
  map_zero' := by ext; simp
  map_add' x y := by
    rw [add_vecMul]
    funext a
    simp only [Pi.add_apply,Function.comp_apply,map_add,add_add_add_comm]

def op := X.row.toIntLinearMap

def V (p : ℕ) := Chain.curve X.op p

theorem leibniz (c : R) (x : Fin r → R) : X.op (c • x) = X.E.op c • x + c • X.op x := by
  have h : X.E.op ∘ (c • x) = X.E.op c • x + c • (X.E.op ∘ x) := funext fun a => X.E.product c (x a)
  change X.E.op ∘ (c • x) + (c • x) ᵥ* X.A = _ + c • (X.E.op ∘ x + x ᵥ* X.A)
  rw [h,smul_vecMul,smul_add,add_assoc]

def ofField (D : Calculus K ι) (A : ι → Matrix (Fin r) (Fin r) K) (i : ι) : RowEquation K r where
  E := ⟨D.diff i,D.product i⟩
  A := A i

theorem field_op (D : Calculus K ι) (A : ι → Matrix (Fin r) (Fin r) K) (i : ι) (x : Row K r) :
    (ofField D A i).op x = D.row A i x := rfl

structure Closed (B : Subring R) : Prop where
  derivative : MapsTo X.E.op B B
  matrix : ∀ a b, X.A a b ∈ B

def restrict {B : Subring R} (h : X.Closed B) : RowEquation B r :=
  ⟨X.E.restrict B h.derivative,fun a b => ⟨_,h.matrix a b⟩⟩

def reduced (p : ℕ) : RowEquation (Modulo R p) r :=
  ⟨X.E.modPrime p,X.A.map (residue R p)⟩

def send (f : R →+* S) : (Fin r → R) →+ (Fin r → S) where
  toFun x := f ∘ x
  map_zero' := funext fun _ => map_zero f
  map_add' a b := funext fun i => map_add f (a i) (b i)

theorem send_basis (f : R →+* S) (a : Fin r) : send f (Pi.single a 1) = Pi.single a 1 := by
  funext b
  change f ((Pi.single a 1 : Fin r → R) b) = (Pi.single a 1 : Fin r → S) b
  by_cases h : b = a <;> simp [h]

theorem send_smul (f : R →+* S) (a : R) (x : Fin r → R) : send f (a • x) = f a • send f x :=
  funext fun i => map_mul f a (x i)

structure Maps (Y : RowEquation S r) (f : R →+* S) : Prop where
  derivative : ∀ a, f (X.E.op a) = Y.E.op (f a)
  matrix : ∀ a b, f (X.A a b) = Y.A a b

theorem inclusion {B : Subring R} (h : X.Closed B) : (X.restrict h).Maps X B.subtype :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

theorem reduction (p : ℕ) : X.Maps (X.reduced p) (residue R p) :=
  ⟨fun a => (X.E.modPrime_map p a).symm,fun _ _ => rfl⟩

variable {X} {Y : RowEquation S r} {f : R →+* S} (H : X.Maps Y f)

include H in
theorem Maps.action (x : Fin r → R) : send f (X.op x) = Y.op (send f x) := by
  funext a
  change f (X.E.op (x a) + ∑ b, x b * X.A b a) = Y.E.op (f (x a)) + ∑ b, f (x b) * Y.A b a
  simp only [map_add,map_mul,map_sum,H.derivative,H.matrix]

include H in
theorem Maps.powers (m : ℕ) (x : Fin r → R) : send f ((X.op^m) x) = (Y.op^m) (send f x) := by
  induction m with
  | zero => rfl
  | succ k ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,H.action,ih]

include H in
theorem Maps.curvature (p m : ℕ) (x : Fin r → R) : send f ((X.V p^m) x) = (Y.V p^m) (send f x) := by
  have he (y : Fin r → R) : send f (X.V p y) = Y.V p (send f y) := by
    simp only [V,Chain.curve,LinearMap.sub_apply,map_sub,H.action,H.powers]
  induction m with
  | zero => rfl
  | succ k ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,he,ih]

end RowEquation

end SharpPeriods.Arithmetic

end

/-!
## Nilpotence under pullback to an Euler direction

Take a sufficiently high prime power to dominate the
nilpotence indices of all ordinary coordinate
derivatives. Their pure powers alone remain in the
pulled back prime curvature.
-/

noncomputable section

set_option autoImplicit false

open Set Function Matrix SharpPeriods.Lattice

namespace SharpPeriods.Arithmetic.RowEquation

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] {r : ℕ}
    (X : ι → RowEquation R r) (Y : RowEquation S r) (f : R →+* S) (a : ι → S)
    (hc : ∀ x, Y.op (send f x) = ∑ i, a i • send f ((X i).op x))
    (hd : ∀ i j, Function.Commute (X i).op (X j).op)
    {p : ℕ} (hp : p.Prime)

def Kills (W : RowEquation R r) (p k : ℕ) :=
  ∀ b : Fin r, send (residue R p) ((W.op^k) (Pi.single b 1)) = 0

theorem Kills.mono {W : RowEquation R r} {k l : ℕ} (h : W.Kills p k) (hl : k ≤ l) :
    W.Kills p l := by
  intro b
  rw [← Nat.sub_add_cancel hl,pow_add,Module.End.mul_apply,(W.reduction p).powers,h,map_zero]

theorem Kills.send {W : RowEquation R r} {k : ℕ} (h : W.Kills p k) (b : Fin r) :
    RowEquation.send ((residue S p).comp f) ((W.op^k) (Pi.single b 1)) = 0 := by
  funext i
  obtain ⟨u,hu⟩ := (residue_zero ..).mp (congrFun (h b) i)
  change residue S p (f ((W.op^k) (Pi.single b 1) i)) = 0
  rw [hu,map_mul,map_natCast,map_mul,map_natCast,cast_zero,zero_mul]

def Periodic (Y : RingDerivative S) (p : ℕ) := ∀ x, (Y.modPrime p).op^[p] x = (Y.modPrime p).op x

include hc hd hp in
theorem pull_nil (v : ι → S) (hv : ∀ i, a i = Y.E.op (v i))
    (he : Periodic Y.E p) (hn : ∀ i, ∃ k, (X i).Kills p (p*k)) :
    ∃ m, ∀ b, send (residue S p) ((Y.V p^m) (Pi.single b 1)) = 0 := by
  choose k hk using hn
  let l := Finset.univ.sup k
  let Z := Y.reduced p
  let h := residue S p
  let g := h.comp f
  let W := send (r := r) g
  have hs (x) : Z.op (W x) = ∑ i, h (a i) • W ((X i).op x) := by
    change (Y.reduced p).op (send h (send f x)) = _
    rw [← (Y.reduction p).action,hc,map_sum]
    simp only [send_smul]
    rfl
  have hb (i) : Z.E.op^[p-1] (h (a i)) = h (a i) := by
    rw [hv,← Y.E.modPrime_map]
    exact (Function.iterate_succ_apply _ (p-1) _).symm.trans (by
      rw [Nat.succ_eq_add_one,Nat.sub_add_cancel hp.pos]
      exact he _)
  refine ⟨p^l,fun b => ?_⟩
  have hq := Chain.powers Z.op Z.E.op Z.leibniz (fun i => (X i).op) hd (fun i => h (a i)) W
    hs hp (cast_zero S p) hb (fun i => Z.E.prime_zero hp (cast_zero S p) (h (a i))) l (Pi.single b 1)
  rw [(Y.reduction p).curvature,send_basis,← send_basis g]
  change ((Chain.curve Z.op p)^(p^l)) (W (Pi.single b 1)) = 0
  rw [hq]
  apply Finset.sum_eq_zero
  intro i hi
  have he' : k i ≤ p^l := le_trans (Finset.le_sup hi) (Nat.lt_pow_self hp.one_lt).le
  have hv' := ((hk i).mono (Nat.mul_le_mul_left p he')).send f b
  rw [Module.End.pow_apply] at hv'
  rw [show W _ = 0 from hv',smul_zero]

end SharpPeriods.Arithmetic.RowEquation