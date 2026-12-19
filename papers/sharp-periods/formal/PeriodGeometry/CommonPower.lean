module

public import PeriodGeometry.RingFrame

@[expose] public section

/-!
# Simultaneous evaluation after clearing a denominator

Keep rational field identities and their analytic
evaluations together by clearing the same power on both
sides. A finite family admits a common exponent.
-/

noncomputable section

set_option autoImplicit false

open Set

namespace SharpPeriods.Lattice

variable {R K G : Type*} [CommRing R] [Field K] [CommRing G]
    (f : R →+* K) (g : R →+* G) (c : R)

def AtPower (x : K) (y : G) (k : ℕ) (a : R) : Prop := f a = f (c^k)*x ∧ g a = g (c^k)*y

def CommonPower (x : K) (y : G) : Prop := ∃ k a, AtPower f g c x y k a

namespace AtPower

variable {f g c} {x x' : K} {y y' : G} {k l : ℕ} {a b : R}

theorem raise (h : AtPower f g c x y k a) (m : ℕ) :
    AtPower f g c x y (m+k) (c^m*a) := by
  simp only [AtPower,map_mul,h.1,h.2,pow_add,mul_assoc,and_self]

theorem mono (h : AtPower f g c x y k a) (h' : k ≤ l) : ∃ b, AtPower f g c x y l b :=
  ⟨_,Nat.sub_add_cancel h' ▸ h.raise (l-k)⟩

theorem add (h : AtPower f g c x y k a) (h' : AtPower f g c x' y' k b) :
    AtPower f g c (x+x') (y+y') k (a+b) := by
  simp only [AtPower,map_add,h.1,h.2,h'.1,h'.2,mul_add,and_self]

theorem mul (h : AtPower f g c x y k a) (h' : AtPower f g c x' y' l b) :
    AtPower f g c (x*x') (y*y') (k+l) (a*b) := by
  simp only [AtPower,map_mul,h.1,h.2,h'.1,h'.2,pow_add]
  exact ⟨mul_mul_mul_comm ..,mul_mul_mul_comm ..⟩

end AtPower

namespace CommonPower

theorem scalar (a : R) : CommonPower f g c (f a) (g a) := ⟨0,a,by simp [AtPower]⟩

theorem one : CommonPower f g c 1 1 := by simpa only [map_one] using scalar f g c 1

theorem zero : CommonPower f g c 0 0 := by simpa only [map_zero] using scalar f g c 0

variable {f g c} {x x' : K} {y y' : G}

theorem neg (h : CommonPower f g c x y) : CommonPower f g c (-x) (-y) := by
  obtain ⟨k,a,ha,hb⟩ := h
  exact ⟨k,-a,by simp only [AtPower,map_neg,ha,hb,mul_neg,and_self]⟩

theorem add (h : CommonPower f g c x y) (h' : CommonPower f g c x' y') :
    CommonPower f g c (x+x') (y+y') := by
  obtain ⟨k,a,ha⟩ := h
  obtain ⟨l,b,hb⟩ := h'
  obtain ⟨d,hd⟩ := ha.mono (le_max_left k l)
  obtain ⟨e,he⟩ := hb.mono (le_max_right k l)
  exact ⟨_,_,hd.add he⟩

theorem sub (h : CommonPower f g c x y) (h' : CommonPower f g c x' y') :
    CommonPower f g c (x-x') (y-y') := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add h'.neg

theorem mul (h : CommonPower f g c x y) (h' : CommonPower f g c x' y') :
    CommonPower f g c (x*x') (y*y') := by
  obtain ⟨k,a,ha⟩ := h
  obtain ⟨l,b,hb⟩ := h'
  exact ⟨_,_,ha.mul hb⟩

theorem pow (h : CommonPower f g c x y) (k : ℕ) : CommonPower f g c (x^k) (y^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact one ..
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem inverse {a : R} (ha : a ∣ c) (hx : f a*x=1) (hy : g a*y=1) : CommonPower f g c x y := by
  obtain ⟨b,rfl⟩ := ha
  refine ⟨1,b,?_,?_⟩
  · rw [pow_one,map_mul,mul_right_comm,hx,one_mul]
  · rw [pow_one,map_mul,mul_right_comm,hy,one_mul]

theorem sum {ι : Type*} (s : Finset ι) {x : ι → K} {y : ι → G}
    (h : ∀ i ∈ s, CommonPower f g c (x i) (y i)) :
    CommonPower f g c (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero ..
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem family {ι : Type*} [Fintype ι] {x : ι → K} {y : ι → G}
    (h : ∀ i, CommonPower f g c (x i) (y i)) :
    ∃ (m : ℕ) (a : ι → R), ∀ i, AtPower f g c (x i) (y i) m (a i) := by
  choose k t ht using h
  let m := Finset.univ.sup k
  choose a ha using fun i => (ht i).mono (show k i ≤ m from Finset.le_sup (Finset.mem_univ i))
  exact ⟨m,a,ha⟩

theorem eq_of_observed (hc : f c ≠ 0) (hg : Function.Injective g)
    (h : CommonPower f g c x y) (h' : CommonPower f g c x' y) : x = x' := by
  obtain ⟨k,t,ht,ht'⟩ := h.sub h'
  rw [sub_self,mul_zero,← map_zero g] at ht'
  rw [hg ht',map_zero,map_pow] at ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero _ hc))

theorem observed_of_eq (hc : IsUnit (g c)) (hf : Function.Injective f)
    (h : CommonPower f g c x y) (h' : CommonPower f g c x y') : y = y' := by
  obtain ⟨k,t,ht,ht'⟩ := h.sub h'
  rw [sub_self,mul_zero,← map_zero f] at ht
  rw [hf ht,map_zero,map_pow] at ht'
  have h₁ : g c ^ k * (y-y') = g c ^ k * 0 := ht'.symm.trans (mul_zero _).symm
  exact sub_eq_zero.mp ((hc.pow k).mul_left_cancel h₁)

end CommonPower

end SharpPeriods.Lattice