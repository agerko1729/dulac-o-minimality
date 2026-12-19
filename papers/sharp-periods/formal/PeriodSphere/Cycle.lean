module

public import PeriodSphere.Chart

@[expose] public section

/-!
# Cancellation on each face of the spherical cycle
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

variable {n : ℕ}

def orientation (s : Orthant n) : ℝ := ∏ i, unit (s i)

theorem orientation_sq (s : Orthant n) : orientation s ^ 2 = 1 := by
  rw [orientation,← Finset.prod_pow]
  simp

def flip (i : Fin (n+1)) (s : Orthant n) := Function.update s i (!(s i))

theorem flip_back (i : Fin (n+1)) : Function.Involutive (flip i) := by
  intro s
  ext j
  by_cases h : i = j
  · subst j; simp [flip]
  simp [flip,Function.update_of_ne (Ne.symm h)]

theorem orientation_flip (i : Fin (n+1)) (s : Orthant n) : orientation (flip i s) = -orientation s := by
  unfold orientation
  rw [Fin.prod_univ_succAbove _ i,Fin.prod_univ_succAbove _ i]
  simp [flip,Function.update_of_ne]

theorem flip_face (i : Fin (n+2)) (s : Orthant (n+1)) : face (chart (flip i s)) i = face (chart s) i := by
  ext x : 1
  apply Subtype.ext
  funext j
  change unit (flip i s j) * Real.sqrt ((front i x).weights j) = _
  by_cases h : i = j
  · subst j
    change _ = unit (s i) * Real.sqrt ((front i x).weights i)
    simp [front_self]
  rw [flip,Function.update_of_ne (Ne.symm h)]
  rfl

def chain (n : ℕ) : Chain (sphere n) n := ∑ s, (orientation s : ℂ) • atom (chart s)

theorem opposite (i : Fin (n+2)) :
    ∑ s : Orthant (n+1), (orientation s : ℂ) • atom (face (chart s) i) = 0 := by
  let e := Equiv.ofBijective (flip i) (flip_back i).bijective
  let f (s : Orthant (n+1)) := (orientation s : ℂ) • atom (face (chart s) i)
  have h (s) : f (e s) = - f s := by
    change (orientation (flip i s) : ℂ) • atom (face (chart (flip i s)) i) = _
    rw [orientation_flip,flip_face,Complex.ofReal_neg,neg_smul]
  have he := Equiv.sum_comp e f
  simp only [h,Finset.sum_neg_distrib] at he
  change ∑ s, f s = 0
  apply Finsupp.ext
  intro σ
  have hh := DFunLike.congr_fun he σ
  simp only [Finsupp.neg_apply] at hh
  change _ = (0 : ℂ)
  linear_combination -hh / 2

theorem boundary_chain (n : ℕ) : boundary (sphere (n+1)) n (chain (n+1)) = 0 := by
  simp only [chain,map_sum,map_smul,boundary_atom,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have he (s : Orthant (n+1)) := smul_comm (orientation s : ℂ) (sign i) (atom (face (chart s) i))
  simp only [he,← Finset.smul_sum,opposite,smul_zero]

theorem isCycle (n : ℕ) : IsCycle ∅ n (chain n) := by
  cases n with
  | zero => trivial
  | succ n =>
    change boundary _ n _ ∈ _
    rw [boundary_chain]
    exact Submodule.zero_mem _

def signedClass (n : ℕ) : H (∅ : Set (sphere n)) n := (isCycle n).represents.choose

theorem represents (n : ℕ) : Represents ∅ n (chain n) (signedClass n) :=
  (isCycle n).represents.choose_spec
end SharpPeriods.Sphere
