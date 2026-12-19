module

public import PeriodCycles.Simplex
public import PeriodCycles.Affine
public import PeriodCycles.Subdivision
public import PeriodCycles.Criterion

@[expose] public section

/-!
# Differential forms on Mathlib singular simplices

Use independent barycentric coordinates in the given
vertex order for the Bochner integral. The value is
independent of the extension off the simplex.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Transport Transport.Flags Convexity

namespace Chains

variable {n m : ℕ} {X : Type} [TopologicalSpace X]

def enter (x : simplex n) : Delta n := baryPoint (bary x.val)
  ((bary_mem _).mpr x.2).1 ((bary_mem _).mpr x.2).2

theorem enter_weights (x : simplex n) (i : Fin (n+1)) : (enter x).weights i = bary x.val i := by
  simp only [enter,bary_weights]

theorem enter_continuous (n : ℕ) : Continuous (enter (n := n)) := by
  apply (coordinates_emb n).continuous_iff.mpr
  refine continuous_pi (fun i => ?_)
  change Continuous (fun x : simplex n => (enter x).weights i)
  simp only [enter_weights]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [bary,Fin.cons_zero]
    exact continuous_const.sub (continuous_finsetSum _ (fun j _ => (continuous_apply j).comp continuous_subtype_val))
  · simp only [bary,Fin.cons_succ]
    exact (continuous_apply _).comp continuous_subtype_val

def exit (x : Delta n) : simplex n := by
  refine ⟨Fin.tail (coordinates n x),?_⟩
  have hw : coordinates n x ∈ weights (n+1) := ⟨x.weights_nonneg,x.total_of_fintype⟩
  exact (bary_mem _).mp (by rw [bary_tail hw]; exact hw)

def chart (n : ℕ) : ↥(simplex n) ≃ₜ Delta n where
  toFun := enter
  invFun := exit
  left_inv x := Subtype.ext (funext fun i => (enter_weights x i.succ).trans (Fin.cons_succ _ _ _))
  right_inv x := by
    ext i
    rw [enter_weights]
    exact congrFun (bary_tail ⟨x.weights_nonneg,x.total_of_fintype⟩) i
  continuous_toFun := enter_continuous n
  continuous_invFun := (continuous_pi fun i : Fin n => continuous_weights i.succ).subtype_mk _

/-- Extend off the domain by evaluating at vertex zero.
This choice has no effect on a simplex integral. -/
def asDelta (x : RealSpace n) : Delta n := by
  classical
  exact if h : x ∈ simplex n then enter ⟨x,h⟩ else .single 0

theorem asDelta_mem {x : RealSpace n} (hx : x ∈ simplex n) : asDelta x = enter ⟨x,hx⟩ := by
  simp [asDelta,hx]

def sample (σ : Simp X n) (x : RealSpace n) := σ (asDelta x)

theorem sample_continuous (σ : Simp X n) : ContinuousOn (sample σ) (simplex n) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h : (simplex n).domRestrict (sample σ) = σ ∘ enter :=
    funext (fun x => congrArg σ (asDelta_mem x.2))
  rw [h]
  exact σ.continuous.comp (enter_continuous _)

def integrate (σ : Simp (RealSpace m) n) (ω : RealSpace m → Form n m ℂ) :=
  simplexIntegral (sample σ) ω

theorem integrate_eq {σ : Simp (RealSpace m) n} (ω : RealSpace m → Form n m ℂ)
    {g : RealSpace n → RealSpace m} (he : ∀ x : simplex n, σ (enter x) = g x) :
    integrate σ ω = simplexIntegral g ω :=
  simplex_congr (fun _ hx => (congrArg σ (asDelta_mem hx)).trans (he ⟨_,hx⟩)) (fun _ _ => rfl)

end Chains

end SharpPeriods.Cycles
