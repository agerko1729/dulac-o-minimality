module

public import PeriodSphere.Pairing
public import PeriodStokes.Periods

@[expose] public section

/-!
# Polynomial real descriptions of every form coefficient
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open Stokes.Description
open Volumes (Signs Copy)

abbrev width (n q : ℕ) := arity n q + arity n q

namespace System

variable {a n q : ℕ} (P : System a n q)

def topForm (w : RealSpace ((a+a)+width n q)) : Form n (width n q) ℂ :=
  P.omega (initial w) (suffix w)

@[simp] theorem topForm_append (s : Space a) (x : Ambient n q) :
    P.topForm (Fin.append s x) = P.omega s x := by
  rw [topForm,initial_append,suffix_append]

theorem coefficient_parts (v : Fin n → Ambient n q) : Parts (fun w => P.topForm w v) := by
  let hu := Tuple.copy (Copy.left (a+a) (width n q))
  let hv := Tuple.copy (Copy.right (a+a) (width n q))
  have he := (Parts.poly (coordinates_parts hu hv) P.numerator).mul
    (Parts.const (wedge (decode (arity n q)) (drops n q) v))
  simp only [← scalar_eq] at he
  exact he

theorem coefficients_poly (i : Fin 2) : Tuple (coefficients P.topForm (Cycles.coord i)) := by
  intro j
  have h := P.coefficient_parts (frame (width n q) ∘ (rowIndex n (width n q)).symm j)
  fin_cases i
  · exact h.re
  · exact h.im

theorem coefficient_signs : ∃ d, ∀ i, Signs (mapGraph univ (coefficients P.topForm (Cycles.coord i))) d := by
  have hg (i : Fin 2) : ∃ d, Signs (mapGraph univ (coefficients P.topForm (Cycles.coord i))) d := by
    let h := (Tuple.copy (Copy.right ((a+a)+width n q) ((width n q)^n))).eqv
      ((P.coefficients_poly i).pre (Copy.left ((a+a)+width n q) ((width n q)^n)))
    refine h.of_iff (fun x => ?_)
    exact (and_iff_right (mem_univ _)).symm
  choose d hd using hg
  exact ⟨Finset.univ.sup d,fun i => (hd i).mono (Finset.le_sup (Finset.mem_univ i))⟩

/-- A finite presentation size. The first-order equivalence does
not assert a quantitative estimate for this choice. -/
def size := (a+a)+width n q+n+P.system_signs.choose+P.coefficient_signs.choose

theorem top_regular {N : ℕ} (hN : P.size ≤ N) :
    Triangulating.Regular (sourceFrame (n := n) (q := q)) univ P.bundle.locus P.topForm N := by
  refine ⟨fun t _ => ?_,fun i => ⟨univ,(P.coefficient_signs.choose_spec i).mono ?_,fun _ _ _ _ => mem_univ _⟩⟩
  · simp only [topForm_append]
    exact (P.omega_smooth t).continuous.continuousOn
  unfold size at hN
  omega

end System
end SharpPeriods.Sphere
