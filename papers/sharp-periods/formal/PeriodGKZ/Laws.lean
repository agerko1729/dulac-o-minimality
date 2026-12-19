module

public import PeriodFlat.Volume

@[expose] public section

/-!
# Polynomial GKZ identities for a moment system

The Euler weights are doubled to keep all equations integral.
Only the retained rows have nonzero weights. The box equations
are the quadratic exchanges of powers between two slots.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GKZ

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat Flat.Volume Volumes

abbrev Slot (m d l : ℕ) := Fin (arity m d l)
abbrev Axis (m l : ℕ) := Fin (l+2) ⊕ Fin m

variable {m d l : ℕ}

def atSlot (a : Fin (l+2)) (b : Power m d) : Slot m d l := index m d l (a,b)

def mult (h : Axis m l) (j : Slot m d l) : ℕ :=
  let jb := (index m d l).symm j
  match h with
  | .inl a => if jb.1 = a then 1 else 0
  | .inr i => jb.2.val i

def weight (h : Axis m l) (u : J m d l) : ℕ :=
  match h with
  | .inl _ => 1
  | .inr i => 2*((((number m d l).symm u).val i)+1)

def activeWeight (s : Finset (J m d l)) (h : Axis m l) (u : J m d l) :=
  if u ∈ s then weight h u else 0

abbrev Array (m d l : ℕ) := Flat.Mat (arity m d l) (J m d l)

def euler (D : Sys m d l) (s : Finset (J m d l)) (h : Axis m l) : Array m d l :=
  Matrix.of fun u v =>
    (∑ j, C (↑(2*mult h j) : ℝ) * X j * D.num j u v) +
      if u = v then C (↑(activeWeight s h u) : ℝ) * D.den else 0

def box (D : Sys m d l) (a b : Fin (l+2)) (i j k t : Power m d) : Array m d l :=
  D.cov (atSlot a i) (D.num (atSlot b j)) - D.cov (atSlot a k) (D.num (atSlot b t))

structure Laws (D : Sys m d l) (s : Finset (J m d l)) : Prop where
  flat : D.ZeroCurvature
  scaling : ∀ h, euler D s h = 0
  exchange : ∀ a b i j k t, i.val + j.val = k.val + t.val → box D a b i j k t = 0

end SharpPeriods.GKZ
