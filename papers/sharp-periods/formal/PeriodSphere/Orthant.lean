module

public import PeriodSphere.Chart
public import PeriodStokes.Defined

@[expose] public section

/-!
# The semialgebraic graph of each signed orthant
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open Stokes.Description

variable {n : ℕ}

theorem signed_sqrt (s : Bool) {u v : ℝ} (hu : 0 ≤ u) :
    v^2 = u ∧ 0 ≤ unit s * v ↔ v = unit s * Real.sqrt u := by
  have he := unit_sq s
  constructor
  · rintro ⟨hv,hv'⟩
    have hh : (unit s * v)^2 = u := by rw [mul_pow,he,one_mul,hv]
    rw [← hh,Real.sqrt_sq hv',← mul_assoc,← pow_two,he,one_mul]
  · rintro rfl
    rw [mul_pow,he,one_mul,Real.sq_sqrt hu,← mul_assoc,← pow_two,he,one_mul]
    exact ⟨rfl,Real.sqrt_nonneg _⟩

def side (s : Orthant n) (u v : RealSpace (n+1)) := ∀ i, v i ^ 2 = u i ∧ 0 ≤ unit (s i) * v i

theorem side_test (s : Orthant n) : Stokes.Relation (side s) := by
  intro _ _ _ hu hv
  apply Described.all
  intro i
  have h₁ := ((hv i).mul (hv i)).eqv (hu i)
  have h₂ := (Poly.const 0).le ((Poly.const (unit (s i))).mul (hv i))
  simpa only [pow_two] using h₁.both h₂

theorem defined_orthant (s : Orthant n) : Stokes.Defined ((incl (sphere n)).comp (chart s)) := by
  refine (Stokes.defined_coords n).along (side_test s) (fun x y => ?_)
  change (∀ i, _ ∧ _) ↔ y = orthant s (coordinates n x)
  rw [funext_iff]
  exact forall_congr' (fun i => signed_sqrt _ (x.weights_nonneg i))

theorem sphere_test {k : ℕ} {x : RealSpace k → RealSpace (n+1)} (h : Tuple x) :
    Described (fun z => x z ∈ sphere n) := by
  have ht := (Poly.sum (fun i => (h i).mul (h i))).eqv (Poly.const 1)
  simpa only [sphere,mem_ofPred_eq,pow_two] using ht
end SharpPeriods.Sphere
