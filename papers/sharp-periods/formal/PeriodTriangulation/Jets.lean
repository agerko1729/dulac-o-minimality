module

public import PeriodTriangulation.Tilt
public import PeriodTriangulation.Table
public import SharpLN.PathPolynomial

@[expose] public section

/-!
# Polynomial jets along a tilt

Only the fiber coordinates move. A single degree
bound controls all of the jet coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits

namespace Axis

open MvPolynomial SharpLN.PathPolynomial

variable {n m a D q d : ℕ} (v : Axis m D)

def place (u : RealSpace (a+m)) (z : ℝ) := Fin.append (initial u) (v.tilt (suffix u) z)

@[simp] theorem place_append (t : RealSpace a) (y : RealSpace m) (z : ℝ) :
    v.place (Fin.append t y) z = Fin.append t (v.tilt y z) := by simp [place]

theorem place_linear {f : RealSpace n → RealSpace (a+m)} {u : RealSpace n → ℝ}
    (hf : PolyMap f 1) (hu : Rep u 1) : PolyMap (fun x => v.place (f x) (u x)) 1 :=
  (comp_linear ((Copy.left a m).poly le_rfl) hf).append
    (v.linear (comp_linear ((Copy.right a m).poly le_rfl) hf) hu)

def velocity (a : ℕ) (i : Fin (a+(m+1))) : RPoly (a+(m+1)) :=
  C (Fin.append (0 : RealSpace a) v.val i)

theorem place_deriv (u : RealSpace (a+m)) (z : ℝ) (i : Fin (a+(m+1))) :
    HasDerivAt (fun y => v.place u y i) (eval (v.place u z) (v.velocity a i)) z := by
  induction i using Fin.addCases with
  | left i => simpa [place,velocity] using hasDerivAt_const z (initial u i)
  | right i =>
    simpa [place,tilt,velocity] using ((hasDerivAt_id z).mul_const (v.val i)).const_add (base D (suffix u) i)

variable (p : RPoly (a+(m+1)))

def jet (k : ℕ) (u : RealSpace (a+m)) (z : ℝ) := eval (v.place u z) (SharpLN.PathPolynomial.test (v.velocity a) p k)

theorem jet_zero (u : RealSpace (a+m)) (z : ℝ) : v.jet p 0 u z = eval (v.place u z) p := rfl

theorem jet_deriv (k : ℕ) (u : RealSpace (a+m)) (z : ℝ) :
    HasDerivAt (v.jet p k u) (v.jet p (k+1) u z) z :=
  path_derivative (v.velocity a) (v.place u) z (v.place_deriv u z) _

theorem jet_poly (hd : p.totalDegree ≤ d) (k : ℕ) : polynomialIn (v.jet p k) d := by
  have h := test_degree (v.velocity a) 0 (fun _ => by simp [velocity]) p k
  rw [mul_zero,add_zero] at h
  have hh : Rep (fun z => eval z (SharpLN.PathPolynomial.test (v.velocity a) p k)) d := ⟨_,h.trans hd,fun _ => rfl⟩
  exact lin_comp hh (v.place_linear ((Copy.init _).poly le_rfl) (Rep.var _))

theorem continuous_jet (k : ℕ) : Continuous (Function.uncurry (v.jet p k)) := by
  have h := Cycles.Polynomial.poly_continuous (v.jet_poly p le_rfl k)
  have hs : Continuous (fun w : RealSpace (a+m) × ℝ => (Fin.snoc w.1 w.2 : RealSpace (a+m+1))) := by
    apply continuous_pi
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using continuous_snd
    | cast i => simpa only [Fin.snoc_castSucc,Function.comp_def] using (continuous_apply i).comp continuous_fst
  rw [Function.uncurry_def]
  simpa only [Function.comp_def,Fin.init_snoc,Fin.snoc_last] using h.comp hs

theorem jet_eq (t : RealSpace a) (f : RPoly (m+1))
    (hf : ∀ x, eval x f = eval (Fin.append t x) p) (y : RealSpace m) (k : ℕ) :
    v.jet p k (Fin.append t y) =
      fun z => (Polynomial.derivative^[k] (Directions.along (base D y) v.val f)).eval z := by
  induction k with
  | zero =>
    funext z
    rw [jet_zero,place_append,Function.iterate_zero_apply,Directions.along_eval,hf]
    rfl
  | succ k ih =>
    funext z
    have h := v.jet_deriv p k (Fin.append t y) z
    rw [ih] at h
    rw [Function.iterate_succ_apply']
    exact h.unique (Polynomial.hasDerivAt _ z)

def Good (q : ℕ) : Set (RealSpace a) :=
  {t | ∀ y z, v.jet p q (Fin.append t y) z ≠ 0}

theorem choose_good (hd : p.totalDegree ≤ D) (t : RealSpace a)
    (h : ∃ x, eval (Fin.append t x) p ≠ 0) :
    ∃ (u : Axis m D) (q : ℕ), q ≤ D ∧ t ∈ u.Good p q := by
  have hr : Rep (fun z => eval z p) D := ⟨_,hd,fun _ => rfl⟩
  obtain ⟨f,hf,he⟩ := Cycles.Polynomial.right hr t
  obtain ⟨x,hx⟩ := h
  have hf' : f ≠ 0 := by
    rintro rfl
    have he' := he x
    exact hx (he'.symm.trans (map_zero _))
  obtain ⟨u,hu,hu'⟩ := Directions.exists_direction hf hf'
  let w : Axis m D := ⟨u,hu⟩
  refine ⟨w,f.totalDegree,hf,fun y z => ?_⟩
  rw [w.jet_eq p t f he y]
  exact Directions.along_deriv _ u f hu' z

variable {S : Set (RealSpace (a+m))}

def tower (h : ∀ u ∈ S, initial u ∈ v.Good p q) : Tower S q where
  f j u := v.jet p (q-j) u.val
  continuous j := by
    have h' : Continuous (fun z : S × ℝ => (z.1.val,z.2)) := by fun_prop
    have hh := (v.continuous_jet p (q-j)).comp h'
    simpa only [Function.comp_def,Function.uncurry_def] using hh
  deriv j hj u z := by
    simpa only [show q-(j+1)+1 = q-j by omega] using v.jet_deriv p (q-(j+1)) u.val z
  nonzero u z _ := by
    simpa only [Nat.sub_zero,append_split] using h _ u.2 (suffix u.val) z

def towerModel (h : ∀ u ∈ S, initial u ∈ v.Good p q) (hd : p.totalDegree ≤ d) :
    (v.tower p h).Model d where
  f j := v.jet p (q-j)
  poly j := v.jet_poly p hd (q-j)
  agrees _ _ := rfl

end Axis


end SharpPeriods.Triangulating
