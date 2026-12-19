module

public import PeriodSphere.Section
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-!
# Holomorphic dependence of the lifted polynomial weight
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open Filter

theorem root_smooth {d : ℂ} (h : 0 < d.re) : ContDiffAt ℂ ⊤ root d := by
  have hs : IsOpen {x : ℂ | 0 < x.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ root {x : ℂ | 0 < x.re} :=
    fun _ hx => (root_holomorphic hx).differentiableWithinAt
  exact (hd.analyticAt (hs.mem_nhds h)).contDiffAt

variable {a n q : ℕ}

def direction (e : Orthant n) (x : RealSpace n) := orthant e (bary x)

theorem direction_mem (e : Orthant n) {x : RealSpace n} (hx : x ∈ simplex n) :
    direction e x ∈ sphere n := by
  have h := (bary_mem x).mpr hx
  exact (Finset.sum_congr rfl (fun i _ => orthant_sq e _ (h.1 i))).trans h.2

theorem direction_continuous (e : Orthant n) : Continuous (direction e) := by
  refine (orthant_continuous e).comp (continuous_pi (fun i => ?_))
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [bary,Fin.cons_zero]; fun_prop
  · simp only [bary,Fin.cons_succ]; exact continuous_apply j

namespace System

variable (P : System a n q)

def complexPoint (z : CSpace a × CSpace (n+1)) : Point n q :=
  Fin.append z.2 (fun i => root (P.denom z.1 z.2 i))

def raw (z : CSpace a × CSpace (n+1)) := P.weight z.1 (P.complexPoint z)

theorem complexPoint_smooth {z : CSpace a × CSpace (n+1)}
    (h : ∀ j, 0 < (P.denom z.1 z.2 j).re) : ContDiffAt ℂ ⊤ P.complexPoint z := by
  apply contDiffAt_pi.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [complexPoint,Fin.append_left]
    exact ((contDiff_apply ℂ _ j).comp contDiff_snd).contDiffAt
  simp only [complexPoint,Fin.append_right]
  have he := (root_smooth (h j)).comp z (P.smooth_denom j).contDiffAt
  exact he

theorem raw_smooth {s : CSpace a} (hs : s ∈ P.region) {y : RealSpace (n+1)} (hy : y ∈ sphere n) :
    ContDiffAt ℂ ⊤ P.raw (s,extendReal y) := by
  have h := P.complexPoint_smooth (z := (s,extendReal y)) (hs _ hy)
  have hh := P.smooth_weight.contDiffAt.comp (s,extendReal y) (contDiffAt_fst.prodMk h)
  exact hh

end System
end SharpPeriods.Sphere
