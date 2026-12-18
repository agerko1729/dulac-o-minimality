module

public import SharpLN.IntrinsicCoordinates
public import SharpLN.ChainSmooth
public import Mathlib.Algebra.MvPolynomial.CommRing
import all SharpLN.ChainSmooth

@[expose] public section

/-!
# Nonsingular intrinsic tests and product charts

The intrinsic projection of a chart has invertible
complex differential. A regular target preimage
therefore lifts to a regular zero on any covering chart.
-/

namespace SharpLN.LN.CellZeros

open Set Function Annular Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {n m k f d : ℕ} {C : Cell n} {δ : ℝ}

abbrev Test (C : Cell n) (m : ℕ) := Fin C.dim → Poly (Fin n) m

variable (G : LN.Chain (C.extend δ) m) (T : Test C m)

def system (z : Space C.dim) (i : Fin C.dim) : ℂ := onGraph (T i) G.value (C.pad z)

theorem smooth {z : Space C.dim} (hz : C.pad z ∈ (C.extend δ).domain) :
    ContDiffAt ℂ 2 (system G T) z := by
  have h : ContDiffAt ℂ 2 G.value (C.pad z) :=
    contDiffAt_pi.mpr fun i => (G.analytic _ hz i).contDiffAt
  exact contDiffAt_pi.mpr fun i =>
    (Annular.onGraph_contDiff (n := 2) h (T i)).comp z C.pad.contDiff.contDiffAt

variable (U : Charts.Member C δ k false)

def chart : Space C.dim → Space C.dim := C.erase ∘ U.chart.map

theorem chart_pad {z : Space C.dim} (hz : z ∈ (Refinement.product U.axes).P (Real.exp U.h)) :
    C.pad (chart U z) = U.chart.map z := C.pad_erase_extend (U.chart.into hz)

theorem chart_diff {z : Space C.dim} (hz : z ∈ (Refinement.product U.axes).P (Real.exp U.h)) :
    DifferentiableAt ℂ (chart U) z := C.erase.differentiableAt.comp _ (U.chart.diff hz)

theorem chart_regular {z : Space C.dim} (hz : z ∈ (Refinement.product U.axes).P (Real.exp U.h)) :
    Injective (fderiv ℂ (chart U) z) := by
  have he : C.pad ∘ chart U =ᶠ[𝓝 z] U.chart.map :=
    Filter.Eventually.mono (((Refinement.product U.axes).isOpen_P _).mem_nhds hz)
      fun _ ht => chart_pad U ht
  have hd := (C.pad.hasFDerivAt.comp z (chart_diff U hz).hasFDerivAt).fderiv
  rw [he.fderiv_eq] at hd
  have hi := U.regular z hz
  rw [hd] at hi
  exact fun _ _ hh => hi (congrArg C.pad hh)

variable (hg : G.Budget f) (ht : ∀ i, (T i).totalDegree ≤ d) (y : Space C.dim)

def tests : Tests (Fin C.dim) (U.p+m) d where
  test j := FrameChart.subst U.chart.right (T j) - MvPolynomial.C (y j)
  degree_le j := (MvPolynomial.totalDegree_sub_C_le _ _).trans
    ((FrameChart.degree_subst_le _ _).trans (ht j))

theorem test_apply {z : Space C.dim} (hz : z ∈ (Refinement.product U.axes).P (Real.exp U.h)) :
    (U.chart.pull (fromOriginal G hg)).system (tests T U ht y) z = system G T (chart U z) - y := by
  funext i
  unfold Annular.Chain.system tests
  simp only [onGraph,map_sub,MvPolynomial.eval_C,Pi.sub_apply,system,chart_pad U hz]
  exact congrArg (fun u => u-y i) (U.chart.pull_output (fromOriginal G hg) (T i) z)

theorem lifts_regular {z : Space C.dim} (hz : z ∈ (Refinement.product U.axes).K 1)
    (he : system G T (chart U z) = y) (hi : Injective (fderiv ℂ (system G T) (chart U z))) :
    (U.chart.pull (fromOriginal G hg)).IsRegularZero (tests T U ht y) z := by
  let A := Refinement.product U.axes
  have hp := A.K_subset_P U.chart.chain.enlarged hz
  have hq : (U.chart.pull (fromOriginal G hg)).system (tests T U ht y) =ᶠ[𝓝 z]
      fun t => (system G T ∘ chart U) t - y :=
    Filter.Eventually.mono ((A.isOpen_P _).mem_nhds hp) fun _ h => test_apply G T U hg ht y h
  have hf := smooth G T (z := chart U z) (by rw [chart_pad U hp]; exact U.chart.into hp)
  have hd := (((hf.differentiableAt (by norm_num)).hasFDerivAt.comp z
    (chart_diff U hp).hasFDerivAt).sub_const y).fderiv
  refine ⟨hz,by rw [test_apply G T U hg ht y hp,he,sub_self],?_⟩
  rw [hq.fderiv_eq,hd]
  have hj := hi.comp (chart_regular U hp)
  exact ⟨hj,LinearMap.injective_iff_surjective.mp hj⟩

end
end SharpLN.LN.CellZeros
