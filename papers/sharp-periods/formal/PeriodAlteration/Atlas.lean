module

public import PeriodAlteration.Projective
public import PeriodGeometry.Rational

@[expose] public section

/-!
# A compact atlas covering the full complement, including unbounded targets
-/

namespace SharpPeriods.Alteration

open Set Filter AlgebraicChart
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Marking the hyperplane at infinity
-/

section AtInfinity

open AlgebraicChart

namespace Projective

variable {n : ℕ} {P : Boxes.CPoly n} {i : Option (Fin n)}

def divisor (i : Option (Fin n)) : Boxes.CPoly n :=
  match i with
  | none => 1
  | some j => MvPolynomial.X j

@[simp] theorem pol_divisor (i : Option (Fin n)) (x : Space n) :
    pol (divisor i) x = den i x := by cases i <;> simp [pol,divisor,den]

def Pull.mark (p : Pull i P) : Pull i P where
  Q := divisor i * p.Q
  k := p.k+1
  nonzero := by
    refine mul_ne_zero ?_ p.nonzero
    cases i <;> simp [divisor]
  eqn t ht := by
    rw [show pol (divisor i * p.Q) t = pol (divisor i) t * pol p.Q t from map_mul _ _ _,
      pol_divisor,p.eqn t ht,pow_succ']
    ring

theorem Pull.mark_eq (p : Pull i P) (x : Space n) :
    pol p.mark.Q x = den i x * pol p.Q x := by
  change MvPolynomial.eval _ (_*_) = _
  rw [map_mul,← pol_divisor]
  rfl

/-- A projective piece keeps the entire compact source, including points over
the hyperplane at infinity. The target map is rational on the good locus. -/
structure Window (P : Boxes.CPoly n) where
  i : Option (Fin n)
  p : Pull i P
  B : Piece (pol p.mark.Q)

namespace Window

variable (W : Window P)

abbrev a := W.B.A.a

abbrev V := W.B.A.V

abbrev K := W.B.K

def y (x : Space (n+W.a)) := evaluate W.B.A.π x

def b : Boxes.CPoly (n+W.a) :=
  match W.i with
  | none => 1
  | some j => W.B.A.π j

theorem b_value (x) : MvPolynomial.eval x W.b = den W.i (W.y x) := by
  unfold b
  split <;> simp_all [den,y,evaluate]

def map (j : Fin n) : Fraction (n+W.a) :=
  ⟨if W.i = some j then 1 else W.B.A.π j,W.b⟩

def target (x : Space (n+W.a)) (j : Fin n) := (W.map j).value x

theorem target_eq (x : Space (n+W.a)) : W.target x = change W.i (W.y x) := by
  ext j
  simp only [target,map,Fraction.value,b_value,change,num,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  split <;> simp [y,evaluate]

theorem eqn {x : Space (n+W.a)} (hx : x ∈ W.V.part) :
    den W.i (W.y x) * pol W.p.Q (W.y x) = mon W.B.A.e (W.V.u x) * pol W.B.A.unit x :=
  (W.p.mark_eq _).symm.trans (W.B.A.eqn x hx)

theorem good_iff {x : Space (n+W.a)} (hx : x ∈ W.V.part) :
    x ∈ W.V.good ↔ den W.i (W.y x) ≠ 0 ∧ pol P (W.target x) ≠ 0 := by
  rw [W.B.A.good_iff hx]
  change pol W.p.mark.Q (W.y x) ≠ 0 ↔ _
  rw [W.p.mark_eq,mul_ne_zero_iff,target_eq]
  by_cases h : den W.i (W.y x) = 0
  · simp [h]
  rw [W.p.eqn _ h,mul_ne_zero_iff]
  simp [h]

theorem regular {x : Space (n+W.a)} (hx : x ∈ W.V.good) (i : Fin n) : (W.map i).regular x := by
  change MvPolynomial.eval x W.b ≠ 0
  rw [b_value]
  exact ((W.good_iff hx.1).mp hx).1

theorem into : MapsTo W.target W.V.good {x | pol P x ≠ 0} :=
  fun _ hx => ((W.good_iff hx.1).mp hx).2

def image : Set (Space n) := W.target '' (W.K ∩ W.V.good)

end Window
end Projective

end AtInfinity

/-!
## A compact atlas covering the full complement, including unbounded targets
-/

section ProjectiveAtlas

open AlgebraicChart

namespace Projective

variable {n : ℕ} {P : Boxes.CPoly n}

structure Atlas (P : Boxes.CPoly n) where
  count : ℕ
  W : Fin count → Window P
  cover : ∀ x, pol P x ≠ 0 → ∃ j, x ∈ (W j).image

theorem atlas {P : Boxes.CPoly n} (hP : P ≠ 0) : Nonempty (Atlas P) := by
  classical
  let S i := Classical.choice (pull i hP)
  have hh i := polynomial_cover (isCompact_closedBall (0 : Space n) 1) (S i).mark.nonzero
  choose t hcov using hh
  let J := Σ i : Option (Fin n), {C // C ∈ t i}
  let e := Fintype.equivFin J
  let W (j : J) : Window P := ⟨j.1,S j.1,j.2.val⟩
  refine ⟨⟨Fintype.card J,fun i => W (e.symm i),fun x hx => ?_⟩⟩
  obtain ⟨i,hi,hi'⟩ := choose_chart x
  have hn := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hi)
  obtain ⟨A,hA,p,hp,heval⟩ := hcov i (change i x) (by simpa using hi')
  let j : J := ⟨i,A,hA⟩
  refine ⟨e j,?_⟩
  simp only [Equiv.symm_apply_apply]
  have hy : (W j).y p = change i x := heval
  have ht : (W j).target p = x := by rw [Window.target_eq,hy]; exact change_change i x hn
  refine ⟨p,⟨hp,((W j).good_iff (A.part hp)).mpr ?_⟩,ht⟩
  rw [hy,ht]
  exact ⟨by change den i (change i x) ≠ 0; simp [hn],hx⟩

end Projective

end ProjectiveAtlas

end
end SharpPeriods.Alteration
