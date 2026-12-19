module

public import PeriodNil.Annihilator

@[expose] public section

/-!
# Uniform divisibility for each ordinary coordinate derivative
-/

namespace SharpPeriods.Nil

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Reduction of additive operators on any integral module
-/

section ModP

namespace Weyl

variable (V : Type) [AddCommGroup V] (p : ℕ)

def multiples : AddSubgroup V := AddMonoidHom.range (p : Op V)

abbrev Residue := V ⧸ multiples V p

variable {V}

def π : V →+ Residue V p := QuotientAddGroup.mk' _

theorem divisible (v : V) : π p v = 0 ↔ ∃ w, p • w = v :=
  QuotientAddGroup.eq_zero_iff v

theorem surj : Function.Surjective (π (V := V) p) := QuotientAddGroup.mk'_surjective _

def down (f : Op V) : Op (Residue V p) :=
  QuotientAddGroup.map _ _ f (by
    rintro _ ⟨a,rfl⟩
    exact ⟨f a,(map_nsmul f p a).symm⟩)

theorem down_eq (f : Op V) (v : V) : down p f (π p v) = π p (f v) :=
  QuotientAddGroup.map_mk ..

theorem residue_ext {f g : Op (Residue V p)} (h : ∀ v, f (π p v) = g (π p v)) : f = g := by
  apply AddMonoid.End.ext
  intro z
  obtain ⟨v,rfl⟩ := surj p z
  exact h v

def reduce : Op V →+* Op (Residue V p) where
  toFun := down p
  map_one' := residue_ext p fun v => down_eq p 1 v
  map_mul' f g := residue_ext p fun v => by rw [apply_mul,down_eq,down_eq,down_eq,apply_mul]
  map_zero' := residue_ext p fun v => by rw [down_eq,apply_zero,apply_zero,map_zero]
  map_add' f g := residue_ext p fun v => by rw [apply_add,down_eq,down_eq,down_eq,apply_add,map_add]

theorem reduce_eq (f : Op V) (v : V) : reduce p f (π p v) = π p (f v) := down_eq p f v

theorem reduce_char : (p : Op (Residue V p)) = 0 := by
  refine residue_ext p fun v => ?_
  rw [AddMonoid.End.natCast_apply,← map_nsmul,apply_zero,divisible]
  exact ⟨v,rfl⟩

theorem reduce_two (hp : Odd p) (v : Residue V p) (h : (2 : Op (Residue V p)) v = 0) : v = 0 := by
  have he : p • v = 0 := by
    rw [← AddMonoid.End.natCast_apply,reduce_char,apply_zero]
  have hn : (2:ℕ) • v = 0 := h
  obtain ⟨k,hk⟩ := hp
  have hh : (k*2+1) • v = 0 := by rwa [show k*2+1 = p by omega]
  simpa only [add_smul,mul_smul,hn,smul_zero,one_smul,zero_add] using hh

end Weyl

end ModP

/-!
## Uniform divisibility for each ordinary coordinate derivative
-/

section RowDivision

open Volumes Connection

namespace Weyl

variable {m d l p : ℕ} {V R : Type} [AddCommGroup V] [CommRing R]

theorem Relations.map {I S B : Type} [Ring S] [Ring B] {X T : I → S}
    (h : Relations X T) (g : S →+* B) : Relations (g ∘ X) (g ∘ T) where
  position i j := (h.position i j).map g
  derivative i j := (h.derivative i j).map g
  disjoint i j e := (h.disjoint i j e).map g
  diagonal i := by simpa only [Function.comp_apply,map_mul,map_one,map_add] using congrArg g (h.diagonal i)

/-- All coordinate exponents are uniform in the prime and the row. -/
theorem row_division {x : Index m d l → R} {k : Index m d l → ℕ} (h : Certified x k)
    (f : R →+* Op V) (T : Index m d l → Op V)
    (hd : ∀ i a, ∃ b, T i*f a = f a*T i+f b) (hw : Relations (f ∘ x) T) (v : V)
    (he : ∀ a, ∃ c : ℕ, (2*euler (mult a) (f ∘ x) T+(c:Op V)) v = 0)
    (hb : ∀ a b i j k t, i.val+j.val=k.val+t.val → (T (a,i)*T (b,j)) v = (T (a,k)*T (b,t)) v)
    (hp : p.Prime) (ho : Odd p) (i : Index m d l) : ∃ w : V, p • w = (T i ^ (p*k i)) v := by
  let g := reduce (V := V) p
  let c := g.comp f
  let U := g ∘ T
  have hd' j a : ∃ b, U j*c a = c a*U j+c b := by
    obtain ⟨b,hb'⟩ := hd j a
    exact ⟨b,by simpa only [U,c,Function.comp_apply,RingHom.comp_apply,map_mul,map_add] using congrArg g hb'⟩
  have he' a : ∃ b : ℕ, (2*euler (mult a) (c ∘ x) U+(b:Op (Residue V p))) (π p v) = 0 := by
    obtain ⟨b,hb'⟩ := he a
    have hh : 2*euler (mult a) (c ∘ x) U+(b:Op (Residue V p)) =
        g (2*euler (mult a) (f ∘ x) T+b) := by
      simp only [euler,map_add,map_mul,map_ofNat,map_sum,map_natCast,c,U,Function.comp_apply,RingHom.comp_apply]
    exact ⟨b,by rw [hh,reduce_eq,hb',map_zero]⟩
  have hb' a b j j' t t' (h' : j.val+j'.val=t.val+t'.val) :
      (U (a,j)*U (b,j')) (π p v) = (U (a,t)*U (b,t')) (π p v) := by
    simp only [U,Function.comp_apply,← map_mul,g,reduce_eq,hb a b j j' t t' h']
  have hh := annihilation h c U hp (reduce_char p) (reduce_two p ho) hd' (hw.map g)
    (π p v) he' hb' i
  apply (divisible p _).mp
  rwa [← reduce_eq, map_pow]

end Weyl

end RowDivision

end
end SharpPeriods.Nil
