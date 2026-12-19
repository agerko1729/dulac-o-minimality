module

public import PeriodSphere.Section
public import PeriodSphere.Orthant
public import PeriodSphere.Parts
public import PeriodStokes.Tame

@[expose] public section

/-!
# Semialgebraic descriptions of the lifts and the open branch
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open Stokes.Description

namespace System

variable {a n q : ℕ} (P : System a n q)

def graphAt (s : Space a) (y : RealSpace (n+1)) (w : Ambient n q) :=
  w ∈ P.bundle.locus s ∧ Y (read w) = extendReal y ∧ ∀ j, 0 < (Z (read w) j).re

theorem graphAt_iff (s : P.branch) (y : sphere n) (w : Ambient n q) :
    P.graphAt s.val y.val w ↔ w = write (P.point (read s.val) y.val) := by
  constructor
  · rintro ⟨he,hy,hz⟩
    have hr : Z (read w) = fun j => root (P.denom (read s.val) (extendReal y.val) j) := by
      funext j
      apply (root_unique (s.2 y.val y.2 j)).mp
      refine ⟨hz j,?_⟩
      simpa only [system,Fin.cons_succ,hy,Pi.one_apply] using congrFun he j.succ
    have hh := recover (read w)
    rw [hy,hr] at hh
    exact (write_read w).symm.trans (congrArg write hh.symm)
  · rintro rfl
    refine ⟨P.lift.mem s y,?_,fun j => ?_⟩
    · rw [read_write,Y_point]
    rw [read_write,Z_point]
    exact root_positive (s.2 _ y.2 j)

theorem graphAt_test (s : Space a) : Stokes.Relation (P.graphAt s) := by
  intro _ y w hy hw
  have h₁ := P.described (fun i => Poly.const (s i)) hw
  have h₂ (i : Fin (n+1)) := (Parts.decode hw (Fin.castAdd q i)).eqv (Parts.ofReal (hy i))
  have h₃ (i : Fin q) := (Parts.decode hw (Fin.natAdd (n+1) i)).positive
  exact h₁.both (((Described.all h₂).of_iff (fun _ => funext_iff.symm)).both (Described.all h₃))

def simplexAt (s : P.branch) (e : Orthant n) : Simp (P.bundle.space s.val) n := (P.lift.mapAt s).comp (chart e)

theorem simplex_tame (s : P.branch) (e : Orthant n) :
    P.simplexAt s e ∈ tame (incl (P.bundle.locus s.val)) n :=
  Stokes.tame_of_defined ((defined_orthant e).along (P.graphAt_test s.val)
    (fun x z => P.graphAt_iff s (chart e x) z))

theorem branch_test : Described (· ∈ P.branch) := by
  let Q (s : Space a) (y : RealSpace (n+1)) := ∀ j, 0 < (P.denom (read s) (extendReal y) j).re
  have hd : Described (fun s => ∃ y, y ∈ sphere n ∧ ¬ Q s y) := by
    refine Described.ex (fun hu hv => (sphere_test hv).both (Described.neg (Described.all (fun j => ?_))))
    apply Parts.positive
    refine Parts.poly ?_ (P.D j)
    rintro (i|i)
    · exact Parts.decode (Tuple.copy hu) i
    · exact Parts.ofReal (hv i)
  refine hd.neg.of_iff (fun s => ?_)
  simp only [not_exists,not_and,not_not]
  rfl

end System
end SharpPeriods.Sphere
