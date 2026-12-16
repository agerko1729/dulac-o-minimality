module

public import DulacOmin.IndexSign

@[expose] public section

/-!
# Odd winding along the simple loop in the index proof

The argument in
[Dulac.Dynamics.Turning](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Dulac/Dynamics/Turning.lean),
in the project maintained by Alex Gerko,
uses reversal of a half-period secant to exclude zero winding.
With the angle lift for all forward chords this gives an odd
winding number, including for compatible loops with corners.
-/

noncomputable section
open Set Dulac
namespace DulacOmin.Index

variable {V : Plane → Plane} {f : ℝ → Plane} {F : Plane → ℝ} {c : ℝ}

/-- Interchange reverses the chord. The constant increment of
its lifted angle is therefore an odd multiple of π. -/
theorem Secant.odd_increment (hs : Secant f F c) (hf : Simple f) :
    ∃ n : ℤ, c = (2 * (n : ℝ) + 1) * Real.pi := by
  let u : ℝ := 1/2
  have hp : (0,u) ∈ strip := by norm_num [u,strip]
  have hq : (u,1) ∈ strip := by norm_num [u,strip]
  have he : chord f (u,1) = -chord f (0,u) := by
    change vec (f 1 - f u) = -vec (f u - f 0)
    rw [show f 1 = f 0 by simpa using hf.per 0, ← map_neg, neg_sub]
  have hπ : Circle.exp (F (u,1)) = Circle.exp (F (0,u) + Real.pi) := by
    apply Subtype.ext
    rw [hs.dir_eq _ hq,he,dir_neg,exp_shift,hs.dir_eq _ hp]
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp hπ
  have hr := hs.reverse 0 u hp.1 hp.2
  rw [zero_add] at hr
  refine ⟨n,?_⟩
  linear_combination hn - hr

theorem Compatible.odd (h : Compatible V f) (hv : Continuous V) :
    Odd (turn (fun t => vec (V (f t)))) := by
  obtain ⟨F,c,hs⟩ := h.toSimple.secant
  obtain ⟨n,hn⟩ := hs.odd_increment h.toSimple
  rw [h.increment hv hs] at hn
  have he := mul_right_cancel₀ Real.pi_pos.ne' hn
  exact ⟨n, by exact_mod_cast he⟩

end DulacOmin.Index
