module

public import PeriodGeometry.FractionDerivation
public import PeriodGeometry.FrobeniusRule

@[expose] public section

/-!
# Reducing an additive derivation modulo a prime

Restriction to a differential subring and descent
through a stable ideal preserve the product rule.
In characteristic p the p-th iterate of a derivation
again satisfies this rule.
-/

noncomputable section

set_option autoImplicit false

open Set Function

namespace SharpPeriods.Arithmetic

variable (R : Type*) [CommRing R] (p : ℕ)

def modulus : Ideal R := Ideal.span {(p:R)}

abbrev Modulo := R ⧸ modulus R p

def residue := Ideal.Quotient.mk (modulus R p)

theorem residue_zero (x : R) : residue R p x = 0 ↔ ∃ b, x = (p:R)*b := by
  rw [residue,Ideal.Quotient.eq_zero_iff_mem,modulus,Ideal.mem_span_singleton]
  rfl

theorem cast_zero : (p : Modulo R p) = 0 := by
  rw [← map_natCast (residue R p)]
  exact (residue_zero R p _).mpr ⟨1,(mul_one _).symm⟩

end SharpPeriods.Arithmetic

namespace SharpPeriods.Lattice.RingDerivative

open SharpPeriods.Arithmetic

variable {R S : Type*} [CommRing R] [CommRing S] (D : RingDerivative R)

theorem natCast (n : ℕ) : D.op (n : R) = 0 := by
  rw [← nsmul_one,map_nsmul,D.one,smul_zero]

theorem power (a : R) (n : ℕ) : D.op (a^(n+1)) = (n+1) * a^n * D.op a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,D.product,ih,Nat.cast_succ]; ring

theorem prime_zero {p : ℕ} (hp : p.Prime) (hz : (p:R) = 0) (a : R) : D.op (a^p) = 0 := by
  rw [← Nat.sub_add_cancel hp.pos,D.power,← Nat.cast_succ,Nat.succ_eq_add_one,
    Nat.sub_add_cancel hp.pos,hz,zero_mul,zero_mul]

def restrict (B : Subring R) (h : MapsTo D.op B B) : RingDerivative B where
  op :=
    { toFun := fun x => ⟨D.op x,h x.property⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  product a b := Subtype.ext (D.product a b)

section

variable (f : R →+* S) (hf : Surjective f) (hc : ∀ x, f x = 0 → f (D.op x) = 0)

def next (x : S) := f (D.op (hf x).choose)

include hc in
theorem next_map (x : R) : D.next f hf (f x) = f (D.op x) := by
  have h := hc ((hf (f x)).choose - x) (by rw [map_sub,(hf (f x)).choose_spec,sub_self])
  rw [map_sub,map_sub,sub_eq_zero] at h
  exact h

def descend : RingDerivative S where
  op :=
    { toFun := D.next f hf
      map_zero' := by rw [← f.map_zero,D.next_map _ _ hc,map_zero]
      map_add' := by
        rintro x y
        obtain ⟨x,rfl⟩ := hf x
        obtain ⟨y,rfl⟩ := hf y
        rw [← map_add,D.next_map _ _ hc,D.next_map _ _ hc,D.next_map _ _ hc,map_add,map_add] }
  product := by
    rintro x y
    obtain ⟨x,rfl⟩ := hf x
    obtain ⟨y,rfl⟩ := hf y
    change D.next f hf _ = D.next f hf _ * _ + _ * D.next f hf _
    rw [← map_mul,D.next_map _ _ hc,D.next_map _ _ hc,D.next_map _ _ hc,D.product,map_add,map_mul,map_mul]

end

theorem stable_modulus (p : ℕ) (x : R) (h : residue R p x = 0) : residue R p (D.op x) = 0 := by
  obtain ⟨a,rfl⟩ := (residue_zero ..).mp h
  rw [D.product,D.natCast,zero_mul,zero_add]
  exact (residue_zero ..).mpr ⟨_,rfl⟩

def modPrime (p : ℕ) := D.descend (residue R p) Ideal.Quotient.mk_surjective (D.stable_modulus p)

theorem modPrime_map (p : ℕ) (x : R) :
    (D.modPrime p).op (residue R p x) = residue R p (D.op x) := D.next_map _ _ (D.stable_modulus _) _

theorem prime_product {p : ℕ} (hp : p.Prime) (hz : (p:R) = 0) (a b : R) :
    D.op^[p] (a*b) = D.op^[p] a * b + a * D.op^[p] b := by
  let H := fun k b => D.op^[k] a * b
  have he (k x) : D.op (H k x) = H k (D.op x) + H (k+1) x := by
    simp only [H,D.product,iterate_succ_apply',add_comm]
  have ht := prime_rule D.op D.op H he hp (fun _ => by rw [nsmul_eq_mul,hz,zero_mul]) b
  exact ht.trans (add_comm ..)

def defect {p : ℕ} (hp : p.Prime) (hz : (p:R) = 0) : RingDerivative R where
  op := (D.op.toIntLinearMap^p).toAddMonoidHom - D.op
  product a b := by
    change (D.op.toIntLinearMap^p) (a*b)-D.op (a*b) =
      ((D.op.toIntLinearMap^p) a - D.op a)*b + a*((D.op.toIntLinearMap^p) b - D.op b)
    simp only [Module.End.pow_apply]
    change D.op^[p] (a*b)-D.op (a*b) = (D.op^[p] a - D.op a)*b + a*(D.op^[p] b - D.op b)
    rw [D.prime_product hp hz,D.product]
    ring

theorem defect_apply {p : ℕ} (hp : p.Prime) (hz : (p:R) = 0) (x : R) :
    (D.defect hp hz).op x = D.op^[p] x - D.op x := by
  change (D.op.toIntLinearMap^p) x - _ = _
  rw [Module.End.pow_apply]
  rfl

end SharpPeriods.Lattice.RingDerivative