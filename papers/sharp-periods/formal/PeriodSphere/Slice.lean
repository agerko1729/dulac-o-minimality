module

public import PeriodSphere.Presentation
public import PeriodSphere.Moment
public import PeriodConverse.Reduct

@[expose] public section

/-!
# Recovering the primitive real moments from complex branch graphs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open SharpLN.Filtration Converse Stokes.Description
open Volumes (Copy)

variable {a b : ℕ} {L : Assignment}

theorem preimage {f : RealSpace a → RealSpace b} {S : Set (RealSpace b)}
    (h : Def L S) (hf : Tuple f) : Def L (f ⁻¹' S) := by
  have he := (Tuple.copy (Copy.right a b)).eqv (hf.pre (Copy.left a b))
  have hh := Def.exists_append (L := L) ((Def.signs L he.choose_spec).inter (h.copy (Copy.right a b)))
  change Def L {x | ∃ y, suffix (Fin.append x y) = f (initial (Fin.append x y)) ∧
    suffix (Fin.append x y) ∈ S} at hh
  simp only [initial_append,suffix_append,exists_eq_left] at hh
  exact hh

namespace Regularized

variable {k n q : ℕ} (p : Fin q → RPoly (k+n)) (H : RPoly q)

/-- Real input, real output, and zero imaginary coordinates. -/
def slice (x : RealSpace ((k+1)+1)) : RealSpace (((k+1)+(k+1))+2) :=
  Fin.append (real (Fin.init x)) ![x (Fin.last (k+1)),0]

theorem slice_poly (k : ℕ) : Tuple (slice (k := k)) := by
  refine ((Tuple.copy (Copy.init (k+1))).append (fun _ => Poly.const 0)).append ?_
  intro i
  fin_cases i
  · exact Poly.var _
  · exact Poly.const _

theorem slice_eq : Volumes.graph (Volumes.radii k) (moment p H) =
    {x | 0 < x (Fin.last k).castSucc} ∩ (slice ⁻¹' (model p H).graph) := by
  ext x
  change (Fin.init x ∈ Volumes.radii k ∧ _) ↔ Fin.init x ∈ Volumes.radii k ∧ _
  refine and_congr_right (fun hs => ?_)
  simp only [mem_preimage,System.graph,mapGraph,mem_ofPred_eq,slice,initial_append,suffix_append,
    valid p H hs,true_and,read_real,period_moment p H hs]
  constructor
  · intro hx
    funext i
    fin_cases i
    · exact hx
    · rfl
  · intro hx
    exact congrFun hx 0

theorem definable (h : Def L (model p H).graph) : Def L (Volumes.graph (Volumes.radii k) (moment p H)) := by
  rw [slice_eq]
  exact (Def.pos_var L _).inter (preimage h (slice_poly k))

end Regularized
end SharpPeriods.Sphere
