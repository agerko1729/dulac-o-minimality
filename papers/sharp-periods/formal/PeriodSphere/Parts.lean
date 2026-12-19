module

public import PeriodSphere.System
public import PeriodStokes.Description

@[expose] public section

/-!
# Real and imaginary polynomial descriptions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open Stokes.Description MvPolynomial

variable {l m : ℕ} {α : Type*}

/-- Real and imaginary parts have real polynomial descriptions. -/
structure Parts (f : RealSpace l → ℂ) : Prop where
  re : Poly (fun x => (f x).re)
  im : Poly (fun x => (f x).im)

namespace Parts

variable {f g : RealSpace l → ℂ}

theorem const (c : ℂ) : Parts (fun _ : RealSpace l => c) := ⟨Poly.const c.re,Poly.const c.im⟩

theorem ofReal {f : RealSpace l → ℝ} (h : Poly f) : Parts (fun x => (f x : ℂ)) := ⟨h,Poly.const _⟩

theorem add (h : Parts f) (h' : Parts g) : Parts (fun x => f x + g x) :=
  ⟨h.re.add h'.re,h.im.add h'.im⟩

theorem mul (h : Parts f) (h' : Parts g) : Parts (fun x => f x * g x) :=
  ⟨by simpa only [Complex.mul_re] using (h.re.mul h'.re).sub (h.im.mul h'.im),
    by simpa only [Complex.mul_im] using (h.re.mul h'.im).add (h.im.mul h'.re)⟩

theorem sq (h : Parts f) : Parts (fun x => f x ^ 2) := by simpa only [pow_two] using h.mul h

theorem poly {u : RealSpace l → α → ℂ} (h : ∀ i, Parts (fun x => u x i)) (p : MvPolynomial α ℂ) :
    Parts (fun x => eval (u x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact const c
  | add _ _ h₁ h₂ => simp only [eval_add]; exact h₁.add h₂
  | mul_X _ i ih => simp only [eval_mul,eval_X]; exact ih.mul (h i)

theorem decode {u : RealSpace l → Space m} (h : Tuple u) (i : Fin m) :
    Parts (fun x => read (u x) i) := ⟨h (Fin.castAdd m i),h (SharpLN.Formula.rightIndex (by omega) i)⟩

theorem eqv (h : Parts f) (h' : Parts g) : Described (fun x => f x = g x) :=
  ((h.re.eqv h'.re).both (h.im.eqv h'.im)).of_iff (fun _ => Complex.ext_iff.symm)

theorem positive (h : Parts f) : Described (fun x => 0 < (f x).re) :=
  (h.re.le (Poly.const 0)).neg.of_iff (fun _ => not_le)

end Parts

namespace System

variable {a n q : ℕ} (P : System a n q) {s : RealSpace l → Space a} {x : RealSpace l → Ambient n q}

theorem coordinates_parts (hs : Tuple s) (hx : Tuple x) (i : Variable a n q) :
    Parts (fun w => assign (read (s w)) (read (x w)) i) := by
  rcases i with ((i|i)|i)
  · exact Parts.decode hs i
  · exact Parts.decode hx (Fin.castAdd _ i)
  · exact Parts.decode hx (Fin.natAdd _ i)

theorem described (hs : Tuple s) (hx : Tuple x) : Described (fun w => x w ∈ P.bundle.locus (s w)) := by
  have hg (i) := (Parts.poly (coordinates_parts hs hx) (P.eqns i)).eqv (Parts.const 1)
  refine (Described.all hg).of_iff (fun z => ?_)
  simp only [bundle,mem_ofPred_eq,funext_iff,Pi.one_apply,system_eq]

end System
end SharpPeriods.Sphere
