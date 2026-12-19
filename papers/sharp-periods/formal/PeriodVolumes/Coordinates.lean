module

public import PeriodVolumes.Arrangement
public import PeriodVolumes.Polynomial

@[expose] public section

/-!
# Coordinates of the full labeled coefficient space

The ordering is immaterial. Evaluation in the coefficient and
integration variables together costs one degree more than evaluation
at fixed coefficients.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Connection Boxes MvPolynomial

variable {m d l n : ℕ}

abbrev Index (m d l : ℕ) := Fin (l+2) × Power m d

def arity (m d l : ℕ) := Fintype.card (Index m d l)

theorem arity_le (m d l : ℕ) : arity m d l ≤ (l+2)*(d+1)^m := by
  classical
  let p (e : Power m d) (j : Fin m) : Fin (d+1) :=
    ⟨e.val j, Nat.lt_succ_of_le ((Finsupp.le_degree j e.val).trans e.property)⟩
  have hp : Function.Injective p := by
    intro x y h
    apply Subtype.ext
    exact Finsupp.ext fun i => congrArg Fin.val (congrFun h i)
  have h : Fintype.card (Power m d) ≤ (d+1)^m := by
    simpa using Fintype.card_le_of_injective p hp
  simpa only [arity,Index,Fintype.card_prod,Fintype.card_fin] using Nat.mul_le_mul_left (l+2) h

def index (m d l : ℕ) : Index m d l ≃ Fin (arity m d l) := Fintype.equivFin _

def decode (z : RealSpace (arity m d l)) : Arrangement m d l :=
  fun i e => z (index m d l (i,e))

def encode (s : Arrangement m d l) : RealSpace (arity m d l) :=
  fun j => s ((index m d l).symm j).1 ((index m d l).symm j).2

@[simp] theorem decode_encode (s : Arrangement m d l) : decode (encode s) = s := by
  funext i e
  simp [decode,encode]

@[simp] theorem encode_decode (z : RealSpace (arity m d l)) : encode (decode z) = z := by
  funext i
  simp [decode,encode]

theorem decode_continuous (m d l : ℕ) : Continuous (decode (m := m) (d := d) (l := l)) :=
  continuous_pi fun _ => continuous_pi fun _ => continuous_apply _

theorem encode_continuous (m d l : ℕ) : Continuous (encode (m := m) (d := d) (l := l)) :=
  continuous_pi fun _ => (continuous_apply _).comp (continuous_apply _)

def weightedGraph (G : Set (Arrangement m d l)) : Set (RealSpace (arity m d l + 1)) :=
  graph (decode ⁻¹' (G ∩ admissible m d l)) (fun s => approximation (decode s))

/-- A polynomial description of evaluation after a linear
substitution in the coefficient variables. -/
theorem eval_rep {s : RealSpace n → Arrangement m d l} {x : RealSpace n → RealSpace m}
    (hs : ∀ i e, Rep (fun z => s z i e) 1) (hx : Copy x) (i : Fin (l+2)) :
    Rep (fun z => eval (x z) (poly (s z) i)) (1+d) := by
  have hh (e : Power m d) : Rep (fun z => eval (x z) (monomial e.1 (1 : ℝ))) d :=
    Rep.evaluate hx _ ((totalDegree_monomial_le _ _).trans e.2)
  have h := Rep.sum (fun e => (hs i e).mul (hh e))
  simpa only [poly,map_sum,eval_monomial,one_mul] using h

theorem square_rep {x : RealSpace n → RealSpace m} (hx : Copy x) : Rep (fun z => square (x z)) 2 :=
  Rep.sum fun i => (Rep.coordinate hx i).power 2

theorem decode_rep {x : RealSpace n → RealSpace (arity m d l)} (hx : Copy x)
    (i : Fin (l+2)) (e : Power m d) : Rep (fun z => decode (x z) i e) 1 :=
  Rep.coordinate hx _

end SharpPeriods.Volumes
