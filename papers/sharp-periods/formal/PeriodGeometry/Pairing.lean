module

public import PeriodGeometry.Cartesian
public import PeriodGeometry.Dense
import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

/-!
# Rational pairings with a horizontal section

Use the Cartesian parameters in the numerator and denominator.
The values are complex and the graph records both parts. An
arbitrary constant matrix recovers the square-system rows
from the larger presentation.
-/

noncomputable section

set_option autoImplicit false

open Set SharpLN.LN SharpLN.Formula SharpPeriods.Boxes SharpPeriods.Exponential
open Matrix MvPolynomial

namespace SharpPeriods.Horizontal

variable {k r v b n m l s d L : ℕ}

/-- The denominators must be nonzero on the parameter set. -/
structure Pairing (k r v b : ℕ) where
  numerator : Fin v → Fin r → CPoly k
  denominator : Fin v → CPoly k
  deg_num : ∀ i j, (numerator i j).totalDegree ≤ b
  deg_den : ∀ i, (denominator i).totalDegree ≤ b

namespace Pairing

variable (Q : Pairing k r v b) (K : Rect r l)

def row (x : RealSpace k) (i : Fin v) (j : Fin r) := eval (liftReal x) (Q.numerator i j)

def den (x : RealSpace k) (i : Fin v) := eval (liftReal x) (Q.denominator i)

def pair (x : RealSpace k) (w : Fin r → ℂ) (i : Fin v) : ℂ :=
  (∑ j, Q.row x i j * w j) / Q.den x i

def value (X : RealSpace k → Fin r → ℂ) (x : RealSpace k) := Grid.split (Q.pair x (X x))

def regular (W : Set (RealSpace k)) : Prop := ∀ x ∈ W, ∀ i, Q.den x i ≠ 0

def input (v n m : ℕ) (j : Fin k) := (j.natAdd (v+v)).castAdd (n+m)

def output (k n m : ℕ) (j : Fin (v+v)) := (j.castAdd k).castAdd (n+m)

def valueVar (i : Fin v) : CPoly (((v+v)+k)+(n+m)) :=
  X (output k n m (i.castAdd v)) + C Complex.I * X (output k n m (i.natAdd v))

theorem valueVar_degree (i : Fin v) : (valueVar (n := n) (k := k) (m := m) i).totalDegree ≤ 1 := by
  unfold valueVar
  exact (totalDegree_add ..).trans (max_le (by simp) ((totalDegree_mul ..).trans (by simp)))

def system (n m : ℕ) : SectorTests ((v+v)+k) n m l v k (b+1) where
  left i := valueVar i * rename (input v n m) (Q.denominator i)
  row i j := ∑ t, rename (input v n m) (Q.numerator i t) * C (K t j)
  test i := X (input v n m i)
  deg_left i := by
    refine (totalDegree_mul ..).trans ?_
    exact (Nat.add_le_add (valueVar_degree i) ((totalDegree_rename_le ..).trans (Q.deg_den _))).trans_eq
      (Nat.add_comm _ _)
  deg_row i j := by
    apply totalDegree_finsetSum_le
    intro t _
    exact (totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_rename_le ..).trans (Q.deg_num ..))
      (by simp))
  deg_test i := by simp

variable (H : ComplexSystem n m s d L 16) (w : RealSpace (v+v)) (x : RealSpace k) (z : Space n)

theorem arguments_input : SectorTests.arguments H (Fin.append w x) z ∘ input v n m = liftReal x := by
  funext i
  simp [input,SectorTests.arguments,liftReal]

theorem system_cartesian : (Q.system K n m).cartesian H (Fin.append w x) z = Fin.append x (Grid.split z) := by
  unfold SectorTests.cartesian
  congr 1
  funext i
  simp [system,input,SectorTests.arguments,liftReal]

theorem eval_valueVar (i : Fin v) :
    eval (SectorTests.arguments H (Fin.append w x) z) (valueVar i) =
      (w (i.castAdd v) : ℂ) + Complex.I*w (i.natAdd v) := by
  simp only [valueVar,output,eval_add,eval_mul,eval_X,eval_C,SectorTests.arguments,liftReal,Fin.append_left]

theorem equations_iff (M : Rect l r) (u : Fin r → ℂ) (hk : K * M = 1) (hn : ∀ i, Q.den x i ≠ 0) :
    (∀ i, eval (SectorTests.arguments H (Fin.append w x) z) ((Q.system K n m).left i) =
        ∑ j, eval (SectorTests.arguments H (Fin.append w x) z) ((Q.system K n m).row i j) * (M *ᵥ u) j) ↔
      w = Grid.split (Q.pair x u) := by
  have he (i : Fin v) : (∑ j, (∑ t, Q.row x i t * K t j) * (M *ᵥ u) j) =
      ∑ t, Q.row x i t * u t := by
    change (Q.row x i ᵥ* K) ⬝ᵥ (M *ᵥ u) = Q.row x i ⬝ᵥ u
    rw [← dotProduct_mulVec,mulVec_mulVec,hk,one_mulVec]
  simp only [system,eval_mul,eval_rename,arguments_input,eval_valueVar,map_sum,eval_C]
  change (∀ i, ((w (i.castAdd v) : ℂ)+Complex.I*w (i.natAdd v)) * Q.den x i =
    ∑ j, (∑ t, Q.row x i t * K t j) * (M *ᵥ u) j) ↔ _
  simp_rw [he,← eq_div_iff (hn _)]
  change (∀ i, (w (i.castAdd v) : ℂ)+Complex.I*w (i.natAdd v) = Q.pair x u i) ↔ _
  constructor
  · intro h
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Grid.split,Fin.append_left,← h i]; simp
    · rw [Grid.split,Fin.append_right,← h i]; simp
  · rintro rfl i
    rw [Grid.split,Fin.append_left,Fin.append_right,mul_comm Complex.I,Complex.re_add_im]

theorem value_continuous {X : RealSpace k → Fin r → ℂ} {W : Set (RealSpace k)}
    (hn : Q.regular W) (hX : ∀ j, ContinuousOn (fun x => X x j) W) :
    ContinuousOn (Q.value X) W := by
  have hp (p : CPoly k) : Continuous (fun x : RealSpace k => eval (liftReal x) p) :=
    (MvPolynomial.continuous_eval p).comp (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
  have he (i : Fin v) : ContinuousOn (fun x => Q.pair x (X x) i) W :=
    (continuousOn_finsetSum _ fun j _ => (hp (Q.numerator i j)).continuousOn.mul (hX j)).div
      (hp (Q.denominator i)).continuousOn (fun x hx => hn x hx i)
  apply continuousOn_pi.mpr
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [value,Grid.split,Fin.append_left]
    exact Complex.continuous_re.comp_continuousOn (he i)
  · simp only [value,Grid.split,Fin.append_right]
    exact Complex.continuous_im.comp_continuousOn (he i)

/-- Simultaneously output the entire horizontal section. -/
def identity (k r : ℕ) : Pairing k r r 0 where
  numerator i j := C ((1 : Mat r) i j)
  denominator _ := 1
  deg_num _ _ := by simp
  deg_den _ := by simp

theorem identity_regular (W : Set (RealSpace k)) : (identity k r).regular W := by
  simp [regular,den,identity]

theorem identity_value (X : RealSpace k → Fin r → ℂ) :
    (identity k r).value X = fun x => Grid.split (X x) := by
  funext x
  unfold value
  congr 1
  funext i
  simp only [pair,row,den,identity,eval_C,map_one,div_one]
  exact congrFun (Matrix.one_mulVec (X x)) i

end Pairing

end SharpPeriods.Horizontal