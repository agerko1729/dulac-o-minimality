module

public import PeriodIntrinsic.Compose
public import PeriodCycles.Bounds

@[expose] public section

/-!
# Numerical cost and interpretation of a chart density
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Filter Triangulating Stokes Forms
open Volumes hiding Fits

open Cycles.Size (Fits height)
open scoped Topology

namespace Chart

variable {a n m N j : ℕ} (A : Chart a n m) {S : Set (RealSpace (a+n))}
  {g : RealSpace (a+n) → RealSpace m} {T : Set (RealSpace m)}

def piece (S : Set (RealSpace (a+n))) (g : RealSpace (a+n) → RealSpace m) (L : ℂ →L[ℝ] ℝ) :=
  component (A.domain S g) (A.composed g) A.form L

theorem piece_low (hg : Low N j (· ∈ mapGraph S g))
    (hf : Low N j (· ∈ mapGraph A.source A.map)) (ha : Fits N j a) (hn : Fits N j n)
    (hm : Fits N j m) (hu : Fits N j A.width) (L : ℂ →L[ℝ] ℝ) :
    Low N (j+40) (· ∈ familyGraph (fun t => {x | Fin.append t x ∈ A.domain S g}) (A.piece S g L)) := by
  have hv := A.compose_low hg hf ha hn hm hu
  have hd := density_signs hv (A.graph L) (fun _ _ _ => mem_univ _)
  have hp : j ≤ j+6 := by omega
  have hc := (ha.widen hp).inputSize (hn.widen hp) (hu.widen hp) (fits_height N (j+6))
    ((Size.Fits.const N (x := 6) (by decide)).widen (Nat.zero_le (j+6)))
  exact hd.mono ((le_max_right _ _).trans hc)

theorem piece_eq (L : ℂ →L[ℝ] ℝ) (t : RealSpace a) (x : RealSpace n)
    (hx : ContDiffAt ℝ ⊤ (Jet.slice g t) x) (hs : ∀ᶠ y in 𝓝 x, Fin.append t y ∈ S)
    (ht : ∀ᶠ y in 𝓝 x, Jet.slice g t y ∈ T) (e : A.Extension t T (Jet.slice g t x)) :
    A.piece S g L t x = L (A.value t (⟨Jet.slice g t,x,hx,ht⟩ : Test T n) (Cycles.frame n)) := by
  let G := Jet.slice ((A.domain S g).indicator (A.composed g)) t
  have he : G =ᶠ[𝓝 x] A.surface t ∘ Jet.slice g t := by
    filter_upwards [hx.continuousAt.eventually e.agrees,hs,ht] with y hy hS hT
    have hy' : Fin.append t y ∈ A.domain S g := by
      refine ⟨hS,?_⟩
      rw [initial_append]
      exact (hy hT).1
    simp only [G,Jet.slice,indicator_of_mem hy',composed,initial_append,Function.comp_apply]
  have hw : (fun y => A.form (Fin.append t y)) = A.field := by ext; simp [form]
  change L (density G (fun y => A.form (Fin.append t y)) x) = _
  rw [hw]
  exact congrArg (fun w : Form n n ℂ => L (w (Cycles.frame n))) (pullback_congr (η := A.field) he)

end Chart

end SharpPeriods.Intrinsic
