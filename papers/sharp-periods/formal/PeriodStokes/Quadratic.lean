module

public import PeriodStokes.Regularize
public import PeriodCycles.Quantify

@[expose] public section

/-!
# Polynomial description of the two optimizations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Boxes

namespace Regularize

variable {k n m : ℕ} {g : RealSpace n → RealSpace m}

def sq (x y : RealSpace n) := ∑ i, (x i - y i)^2

theorem sq_eq (x y : Space n) : ‖x-y‖^2 = sq (coords n x) (coords n y) :=
  EuclideanSpace.real_norm_sq_eq _

def cost (t : ℝ) (x z y : RealSpace n) (u : ℝ) := u + t*sq z y - 2*t*sq z x

variable (h : ContinuousOn g (simplex n)) (t : ℝ) (i : Fin m)

theorem cost_eq (x : RealSpace n) (z : Space n) (y : (body h i).S) :
    (body h i).candidate t (lift n x) z y =
      cost t x (coords n z) (coords n y) (g (coords n y) i) := by
  simp only [Body.candidate,Body.penalty,sq_eq]
  rfl

theorem criterion (x : RealSpace n) (v : ℝ) : v = map h t x i ↔
    (∃ z ∈ simplex n, ∀ y ∈ simplex n, v ≤ cost t x z y (g y i)) ∧
    ∀ z ∈ simplex n, ∃ y ∈ simplex n, cost t x z y (g y i) ≤ v := by
  rw [map,Body.characterize]
  simp only [cost_eq]
  constructor
  · rintro ⟨⟨z,hz,h₁⟩,h₂⟩
    refine ⟨⟨coords n z,hz,fun y hy => h₁ ⟨lift n y,hy⟩⟩,fun w hw => ?_⟩
    obtain ⟨y,hy⟩ := h₂ (lift n w) hw
    exact ⟨coords n y,y.property,hy⟩
  · rintro ⟨⟨z,hz,h₁⟩,h₂⟩
    refine ⟨⟨lift n z,hz,fun y => h₁ (coords n y) y.property⟩,fun w hw => ?_⟩
    obtain ⟨y,hy,hy'⟩ := h₂ (coords n w) hw
    exact ⟨⟨lift n y,hy⟩,hy'⟩

theorem sq_rep {a b : RealSpace k → RealSpace n} (ha : Copy a) (hb : Copy b) :
    Rep (fun p => sq (a p) (b p)) 2 :=
  Rep.sum (fun j => ((Rep.coordinate ha j).sub (Rep.coordinate hb j)).power 2)

theorem cost_rep {a b c : RealSpace k → RealSpace n} {u : RealSpace k → RealSpace m}
    (ha : Copy a) (hb : Copy b) (hc : Copy c) (hu : Copy u) :
    Rep (fun p => cost t (a p) (b p) (c p) (u p i)) 2 :=
  (((Rep.coordinate hu i).mono (by decide)).add ((Rep.const t 0).mul (sq_rep hb hc))).sub
    ((Rep.const (2*t) 0).mul (sq_rep hb ha))

end Regularize

end SharpPeriods.Stokes
