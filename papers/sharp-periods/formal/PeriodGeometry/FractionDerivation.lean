module

public import PeriodGeometry.Covariant

@[expose] public section

/-!
# Extension of derivations to the fraction field

Differentiate a cleared identity. One denominator gives a
candidate derivative, and cross-multiplication proves
independence of the denominator.
-/

noncomputable section

set_option autoImplicit false

namespace SharpPeriods.Lattice

variable {R : Type*} [CommRing R] [IsDomain R]

structure RingDerivative (R : Type*) [CommRing R] where
  op : R →+ R
  product : ∀ a b, op (a*b) = op a * b + a * op b

namespace RingDerivative

variable (D : RingDerivative R)
local notation "F" => FractionRing R
local notation "φ" => algebraMap R (FractionRing R)

omit [IsDomain R] in
theorem one : D.op 1 = 0 := by
  have h := D.product 1 1
  simp only [one_mul,mul_one] at h
  exact add_eq_left.mp h.symm

def Rule (x y : F) : Prop := ∀ a b : R, x*φ b = φ a → y*φ b + x*φ (D.op b) = φ (D.op a)

theorem of_one_pair {x y : F} {a b : R} (hb : φ b ≠ 0)
    (he : x*φ b = φ a) (hd : y*φ b + x*φ (D.op b) = φ (D.op a)) : D.Rule x y := by
  intro c d h
  have hab : a*d = c*b := by
    apply IsFractionRing.injective R F
    rw [map_mul,map_mul,← he,← h,mul_right_comm]
  have hh := congrArg (fun t => φ (D.op t)) hab
  simp only [D.product,map_add,map_mul] at hh
  apply mul_left_cancel₀ hb
  calc
    _ = (y*φ b + x*φ (D.op b))*φ d + (x*φ b)*φ (D.op d) - (x*φ d)*φ (D.op b) := by ring
    _ = _ := by rw [hd,he,h,hh]; ring

theorem pair (x : F) : ∃ a b : R, φ b ≠ 0 ∧ x*φ b = φ a := by
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (nonZeroDivisors R) x
  exact ⟨a,b,IsFractionRing.to_map_eq_zero_iff.not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp b.property),he⟩

theorem exists_rule (x : F) : ∃ y, D.Rule x y := by
  obtain ⟨a,b,hb,he⟩ := pair x
  refine ⟨(φ (D.op a) - x*φ (D.op b)) / φ b,D.of_one_pair hb he ?_⟩
  rw [div_mul_cancel₀ _ hb,sub_add_cancel]

def value (x : F) : F := (D.exists_rule x).choose

theorem rule (x : F) : D.Rule x (D.value x) := (D.exists_rule x).choose_spec

theorem value_eq {x y : F} {a b : R} (hb : φ b ≠ 0) (he : x*φ b = φ a)
    (hd : y*φ b + x*φ (D.op b) = φ (D.op a)) : D.value x = y :=
  mul_right_cancel₀ hb (add_right_cancel ((D.rule x a b he).trans hd.symm))

theorem value_embed (a : R) : D.value (φ a) = φ (D.op a) := by
  apply D.value_eq (a := a) (b := 1) <;> simp [D.one]

theorem add (x y : F) : D.value (x+y) = D.value x + D.value y := by
  obtain ⟨a,b,hb,he⟩ := pair x
  obtain ⟨c,d,hd,hf⟩ := pair y
  refine D.value_eq (a := a*d+c*b) (b := b*d) (by rw [map_mul]; exact mul_ne_zero hb hd) ?_ ?_
  · simp only [map_add,map_mul,← he,← hf]
    ring
  · simp only [map_add,D.product,map_mul]
    calc
      _ = (D.value x*φ b+x*φ (D.op b))*φ d + (x*φ b)*φ (D.op d)
        + ((D.value y*φ d+y*φ (D.op d))*φ b + (y*φ d)*φ (D.op b)) := by ring
      _ = _ := by rw [D.rule x a b he,D.rule y c d hf,he,hf]

theorem mul (x y : F) : D.value (x*y) = D.value x*y + x*D.value y := by
  obtain ⟨a,b,hb,he⟩ := pair x
  obtain ⟨c,d,hd,hf⟩ := pair y
  refine D.value_eq (a := a*c) (b := b*d) (by rw [map_mul]; exact mul_ne_zero hb hd) ?_ ?_
  · simp only [map_mul,← he,← hf]
    ring
  · simp only [D.product,map_add,map_mul]
    calc
      _ = (D.value x*φ b+x*φ (D.op b))*(y*φ d) + (x*φ b)*(D.value y*φ d+y*φ (D.op d)) := by ring
      _ = _ := by rw [D.rule x a b he,D.rule y c d hf,he,hf]

def extended : F →+ F where
  toFun := D.value
  map_zero' := by simpa using D.value_embed 0
  map_add' := D.add

variable {ι : Type*} (E : ι → RingDerivative R)

def calculus : Calculus F ι := ⟨fun i => (E i).extended,fun i => (E i).mul⟩

theorem regular : (calculus E).Regular R := fun i a => ⟨(E i).op a,((E i).value_embed a).symm⟩

theorem base_eq (i : ι) (a : R) : (calculus E).base (regular E) i a = (E i).op a := by
  apply IsFractionRing.injective R F
  exact ((calculus E).base_eq _ _ _).trans ((E i).value_embed a)

end RingDerivative

end SharpPeriods.Lattice