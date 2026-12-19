module

public import PeriodNil.Weyl

@[expose] public section

/-!
# Nilpotent iterated derivatives on a GKZ row in characteristic p
-/

namespace SharpPeriods.Nil

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The commutative coefficient algebra acting on a row
-/

section Commutant

namespace Weyl

variable {V I R : Type} [AddCommGroup V] [CommRing R]

def Ann (f : R →+* Op V) (v : V) : Ideal R where
  carrier := {a | f a v = 0}
  zero_mem' := by change f 0 v = 0; rw [map_zero,apply_zero]
  add_mem' := by
    intro a b ha hb
    change f (a+b) v = 0
    rw [map_add,apply_add,ha,hb,add_zero]
  smul_mem' := by
    intro a b hb
    change f (a*b) v = 0
    rw [map_mul,apply_mul,hb,map_zero]

variable {W : Type} [Ring W]

theorem image_commutes (f : R →+* W) (a b : R) : Commute (f a) (f b) := by
  change f a*f b=f b*f a
  rw [← map_mul,← map_mul,mul_comm]

def frob {p : ℕ} (hp : p.Prime) (hz : (p:W) = 0) (f : R →+* W) : R →+* W where
  toFun a := f a^p
  map_one' := by rw [map_one,one_pow]
  map_zero' := by rw [map_zero,zero_pow hp.ne_zero]
  map_mul' := fun a b => by rw [map_mul,(image_commutes f a b).mul_pow]
  map_add' := fun a b => by rw [map_add,freshman hp hz (image_commutes f a b)]

/-- Commute with multiplier powers when the commutator is itself
multiplication by a scalar. -/
theorem commute_frobenius {x y t : W} {p : ℕ} (hp : p ≠ 0) (hz : (p:W) = 0)
    (h : t*x=x*t+y) (hy : Commute x y) : Commute t (x^p) := by
  have hs (n : ℕ) : t*x^(n+1) = x^(n+1)*t+((n+1:ℕ):W)*x^n*y := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ x (n+1),← mul_assoc,ih,add_mul,mul_assoc (x^(n+1)),h,mul_add,← mul_assoc,
        mul_assoc _ y x,hy.symm.eq,← mul_assoc, mul_assoc ((n+1:ℕ):W), ← pow_succ,
        Nat.cast_succ (n+1),add_mul,one_mul,add_mul]
      rw [← pow_succ x n]
      abel
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  change t*x^(n+1)=x^(n+1)*t
  rw [hs,hz,zero_mul,zero_mul,add_zero]

theorem envelope (f : R →+* W) (t : I → W)
    (hf : ∀ i a, Commute (t i) (f a)) (hc : ∀ i j, Commute (t i) (t j)) :
    ∃ (A : Type) (_ : CommRing A) (g : A →+* W) (s : R →+* A) (u : I → A),
      (∀ a, g (s a) = f a) ∧ ∀ i, g (u i) = t i := by
  let S := range f ∪ range t
  have hs : S.Pairwise Commute := by
    rintro a (⟨i,rfl⟩|⟨i,rfl⟩) b (⟨j,rfl⟩|⟨j,rfl⟩) _
    · exact image_commutes f i j
    · exact (hf j i).symm
    · exact hf i j
    · exact hc i j
  let B := Subring.closure S
  have hb := Subring.isMulCommutative_closure hs
  let _ : CommRing B := { (inferInstance : Ring B) with mul_comm := hb.is_comm.comm }
  let g : B →+* W := B.subtype
  let s : R →+* B := f.codRestrict B (fun a => Subring.subset_closure (.inl (mem_range_self a)))
  let u (i : I) : B := ⟨t i,Subring.subset_closure (.inr (mem_range_self i))⟩
  exact ⟨B,inferInstance,g,s,u,fun _ => rfl,fun _ => rfl⟩

end Weyl

end Commutant

/-!
## Label and coordinate multipliers for the Euler equations
-/

section Axes

open Volumes Connection

variable {m d l : ℕ} {R S : Type} [CommRing R] [Ring S]

abbrev Axis (m l : ℕ) := Fin (l+2) ⊕ Fin m

def mult (a : Axis m l) (t : Index m d l) : ℕ :=
  match a with
  | .inl b => if t.1=b then 1 else 0
  | .inr i => t.2.val i

theorem weighted_scale (x u : Index m d l → R) (a : Fin (l+2)) :
    Weyl.euler (mult (.inl a)) x u = value x u (.scale a) := by
  unfold Weyl.euler
  rw [Fintype.sum_prod_type]
  simp [mult,value]

theorem weighted_degree (x u : Index m d l → R) (i : Fin m) :
    Weyl.euler (mult (.inr i)) x u = value x u (.degree i) := by
  simp only [Weyl.euler,value,mult,mul_assoc]

theorem map_euler {I : Type} [Fintype I] (f : R →+* S) (w : I → ℕ) (x u : I → R) :
    f (Weyl.euler w x u) = Weyl.euler w (f ∘ x) (f ∘ u) := by
  simp only [Weyl.euler,map_sum,map_mul,map_natCast,Function.comp_apply]

def Certified (x : Index m d l → R) (k : Index m d l → ℕ) :=
  ∀ (A : Type) [CommRing A] (f : R →+* A) (u : Index m d l → A),
    Vanish (f ∘ x) u → ∀ i, u i ^ k i = 0

namespace Weyl

variable {V : Type} [AddCommGroup V]

/-- Use the annihilator of an individual row in a commutative algebra
of operators. The row need not generate the differential module. -/
theorem kill_row {x : Index m d l → R} {k : Index m d l → ℕ} (h : Certified x k)
    (f : R →+* Op V) (U : Index m d l → Op V)
    (hf : ∀ i a, Commute (U i) (f a)) (hc : ∀ i j, Commute (U i) (U j))
    (v : V) (he : ∀ a, euler (mult a) (f ∘ x) U v = 0)
    (hb : ∀ a b i j k t, i.val+j.val=k.val+t.val → (U (a,i)*U (b,j)) v = (U (a,k)*U (b,t)) v) :
    ∀ i, (U i ^ k i) v = 0 := by
  obtain ⟨A,hA,g,s,u,hs,hu⟩ := envelope f U hf hc
  let J := Ann g v
  have he' (a : Axis m l) : euler (mult a) (s ∘ x) u ∈ J := by
    change g _ v = 0
    rw [map_euler]
    simpa only [Function.comp_def,hs,hu] using he a
  have hh (a : Test m d l) : value (s ∘ x) u a ∈ J := by
    cases a with
    | scale a => rw [← weighted_scale]; exact he' _
    | degree a => rw [← weighted_degree]; exact he' _
    | box a b i j k t ht =>
      change g (u (a,i)*u (b,j)-u (a,k)*u (b,t)) v = 0
      simp only [map_sub,map_mul,hu,apply_sub,sub_eq_zero]
      exact hb a b i j k t ht
  let π := Ideal.Quotient.mk J
  have hv : Vanish (π.comp s ∘ x) (π ∘ u) := by
    intro a
    change value (π ∘ s ∘ x) (π ∘ u) a = 0
    rw [← map_value]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hh a)
  intro i
  have hz : u i ^ k i ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_pow]; exact h _ _ _ hv i)
  change g (u i ^ k i) v = 0 at hz
  rwa [map_pow,hu] at hz

end Weyl

end Axes

/-!
## Nilpotent iterated derivatives on a GKZ row in characteristic p
-/

section ActionPower

open Volumes Connection

namespace Weyl

variable {m d l p : ℕ} {V R : Type} [AddCommGroup V] [CommRing R]

theorem annihilation {x : Index m d l → R} {k : Index m d l → ℕ} (h : Certified x k)
    (f : R →+* Op V) (T : Index m d l → Op V)
    (hp : p.Prime) (hz : (p:Op V) = 0) (h₂ : ∀ y : V, (2:Op V) y = 0 → y = 0)
    (hd : ∀ i a, ∃ b, T i*f a = f a*T i+f b) (hw : Relations (f ∘ x) T) (v : V)
    (he : ∀ a, ∃ c : ℕ, (2*euler (mult a) (f ∘ x) T+(c:Op V)) v = 0)
    (hb : ∀ a b i j k t, i.val+j.val=k.val+t.val → (T (a,i)*T (b,j)) v = (T (a,k)*T (b,t)) v) :
    ∀ i, (T i ^ (p*k i)) v = 0 := by
  let g := frob hp hz f
  let U i := T i^p
  have hf (i) (a) : Commute (U i) (g a) := by
    obtain ⟨b,hb⟩ := hd i a
    exact (commute_frobenius hp.ne_zero hz hb (image_commutes f a b)).pow_left p
  have hc (i j) : Commute (U i) (U j) := (hw.derivative i j).pow_pow _ _
  have hh (a : Axis m l) : euler (mult a) (g ∘ x) U v = 0 := by
    obtain ⟨c,hc⟩ := he a
    exact hw.scaled hp hz _ c hc h₂
  have h₀ := kill_row h g U hf hc v hh (fun a b i j k t ht => hw.box _ _ _ _ (hb a b i j k t ht) p)
  intro i
  rw [pow_mul]
  exact h₀ i

end Weyl

end ActionPower

end
end SharpPeriods.Nil
