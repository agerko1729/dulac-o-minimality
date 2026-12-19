module

public import PeriodNil.Frame
public import PeriodGKZ.Laws
public import PeriodBridge.Extension

@[expose] public section

/-!
# Extending the denominator-cleared equations to the complex rational field
-/

namespace SharpPeriods.Nil

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

open Horizontal.Principal SharpPeriods.Lattice Boxes Volumes MvPolynomial

variable {n r : ℕ}

def embed (n : ℕ) : RPoly n →+* FunctionField n :=
  (algebraMap (CPoly n) (FunctionField n)).comp (Bridge.extend n)

def den (D : Bridge.Data n r) : CPoly n := Bridge.extend n D.den

def num (D : Bridge.Data n r) : Horizontal.Ordinary.Numerators n r := fun j a b => Bridge.extend n (D.num j a b)

def matrix (D : Bridge.Data n r) := rationalMatrix (den D) (num D)

theorem denominator (D : Bridge.Data n r) : embed n D.den ≠ 0 := by
  change algebraMap (CPoly n) (FunctionField n) (Bridge.extend n D.den) ≠ 0
  apply IsFractionRing.to_map_eq_zero_iff.not.mpr
  exact (map_ne_zero_iff (Bridge.extend n) (MvPolynomial.map_injective _ Complex.ofRealHom.injective)).mpr D.nonzero

@[simp] theorem coord (i : Fin n) : embed n (X i) = pos i := by simp [embed,Bridge.extend,pos]

theorem diff_embed (i : Fin n) (q : RPoly n) : ordinary.diff i (embed n q) = embed n (pderiv i q) := by
  simp only [embed,RingHom.comp_apply,ordinary_map,Bridge.extend_deriv]

theorem matrix_eq (D : Bridge.Data n r) (i : Fin n) (a b : Fin r) :
    matrix D i a b = embed n (D.num i a b) / embed n D.den := rfl

theorem second (D : Bridge.Data n r) (i j : Fin n) (a b : Fin r) :
    ordinary.row (matrix D) i (matrix D j a) b = embed n (D.cov i (D.num j) a b) / (embed n D.den)^2 := by
  change ordinary.diff i (matrix D j a b) + (∑ t, matrix D j a t * matrix D i t b) =
    embed n (D.den*(pderiv i (D.num j a b))-(pderiv i D.den)*(D.num j a b)+
      ∑ t, D.num j a t*D.num i t b)/(embed n D.den)^2
  simp only [matrix_eq,ordinary.quotient i _ _ (denominator D),diff_embed,div_mul_div_comm,
    map_add,map_sub,map_mul,map_sum,add_div,Finset.sum_div,pow_two]
  rw [mul_comm (embed n D.den) (embed n (pderiv i (D.num j a b))),mul_comm (embed n (pderiv i D.den))]

theorem commutation {D : Bridge.Data n r} (h : D.ZeroCurvature) : ordinary.CommutingRows (matrix D) := by
  apply ordinary.commute_of_standards _ ordinary_commutes
  intro i j a
  rw [ordinary.acts_standard,ordinary.acts_standard]
  funext b
  rw [second,second,show D.cov i (D.num j) = D.cov j (D.num i) from sub_eq_zero.mp (h i j)]

variable {m d l : ℕ} {D : Flat.Volume.Sys m d l} {s : Finset (Flat.Volume.J m d l)}

@[simp] theorem multiplier (a : Axis m l) (i : Index m d l) :
    GKZ.mult a (index m d l i) = mult a i := by cases a <;> simp [GKZ.mult,mult]

theorem scale (h : GKZ.Laws D s) (a : Axis m l) (u v : Flat.Volume.J m d l) :
    (∑ i : Index m d l, ((2*mult a i:ℕ):K m d l)*pos (index m d l i)*matrix D (index m d l i) u v)+
      (if u=v then (GKZ.activeWeight s a u:K m d l) else 0) = 0 := by
  let F := embed (arity m d l)
  have he := congrArg (fun M : GKZ.Array m d l => F (M u v)) (h.scaling a)
  simp only [GKZ.euler,Matrix.of_apply,Matrix.zero_apply,map_add,map_sum,map_mul,map_natCast,
    apply_ite,map_zero,F,coord] at he
  rw [← (index m d l).sum_comp] at he
  simp only [multiplier] at he
  simp only [matrix_eq,← mul_div_assoc,← Finset.sum_div]
  by_cases ht : u=v
  · rw [ite_eq_left ht] at he ⊢
    rw [eq_neg_of_add_eq_zero_left he,← neg_mul,mul_div_cancel_right₀ _ (denominator D),neg_add_cancel]
  rw [ite_eq_right ht,add_zero] at he ⊢
  rw [he,zero_div]

theorem field_law (h : GKZ.Laws D s) : FieldLaw (m := m) (d := d) (l := l) (matrix D) where
  commute := commutation h.flat
  scale a u := ⟨_,scale h a u⟩
  box := by
    intro a b i j k t ht u
    funext v
    have he := sub_eq_zero.mp (h.exchange a b i j k t ht)
    unfold GKZ.atSlot at he
    rw [second,second,he]

theorem uniform_of_gkz (h : GKZ.Laws D s) : Nonempty (UniformModel (den D) (num D)) :=
  field_nil (field_law h)

theorem of_gkz (h : GKZ.Laws D s) :
    Nonempty (NilModel (Bridge.extend _ D.den) (fun i a b => Bridge.extend _ (D.num i a b))) := by
  obtain ⟨A⟩ := uniform_of_gkz h
  exact ⟨A.toNilModel⟩

end
end SharpPeriods.Nil
