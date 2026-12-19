module

public import SharpLN.SmoothSemialgebraic
public import SharpLN.OrdinaryInvariant
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Tangents of smooth sign pieces

For a relatively open subset of a regular level, the
common kernel of the differentials of its equations is
the intrinsic tangent space. Subpieces can only lose
tangent directions.
-/

namespace SharpLN.SmoothSA

open Set Function Filter Ordinary
open scoped Topology ContDiff

noncomputable section

set_option autoImplicit false

variable {m r D D' : ℕ}

theorem smooth_polynomial (p : Pol m) : ContDiff ℝ ω (fun x => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (contDiff_const : ContDiff ℝ ω (fun _ : Space m => c))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    simpa using hp.mul (contDiff_apply ℝ (fun _ : Fin m => ℝ) i)

theorem smooth_equations (p : Fin r → Pol m) : ContDiff ℝ ω (equations p) :=
  contDiff_pi.mpr fun i => smooth_polynomial (p i)

theorem deriv_equations (p : Fin r → Pol m) (x v : Space m) (i : Fin r) :
    fderiv ℝ (equations p) x v i = gradient (p i) x v := by
  have he := DFunLike.congr_fun (fderiv_apply ((smooth_equations p).differentiable
    (by simp) x) i) v
  exact he.symm.trans (DFunLike.congr_fun (polynomial_deriv (p i) x).fderiv v)

namespace Patch

variable (S : Patch m D)

def plane (x : Space m) := (fderiv ℝ (equations S.polys) x).ker

theorem annihilates {x v : Space m} (hx : x ∈ S.source) (hv : v ∈ S.plane x)
    {g : Space m → ℝ} (hg : DifferentiableAt ℝ g x) (he : ∀ y ∈ S.source, g y = 0) :
    fderiv ℝ g x v = 0 := by
  let f := equations S.polys
  let L := fderiv ℝ f x
  have hL : L.range = ⊤ := LinearMap.range_eq_top.mpr (S.rank x hx)
  have hf : HasStrictFDerivAt f L x := (smooth_equations S.polys).contDiffAt.hasStrictFDerivAt (by simp)
  let u := hf.implicitFunction f L hL (f x)
  have hu : HasFDerivAt u L.ker.subtypeL 0 := (hf.to_implicitFunction hL).hasFDerivAt
  have hzero : u 0 = x := hf.implicitFunction_apply_image hL
  have hmem : ∀ᶠ y in 𝓝 (0 : L.ker), u y ∈ S.source := by
    have h₁ := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hf.map_implicitFunction_eq hL)
    have h₂ := (hzero ▸ hu.continuousAt.tendsto).eventually (S.local_eq x hx)
    filter_upwards [h₁,h₂] with y hy hy'
    exact hy' (hy.trans (S.zero _ hx))
  have h : g ∘ u =ᶠ[𝓝 (0 : L.ker)] fun _ => 0 := hmem.mono fun y hy => he _ hy
  have h' := (hzero.symm ▸ hg.hasFDerivAt).comp 0 hu
  have hc := DFunLike.congr_fun (h.fderiv_eq (𝕜 := ℝ)) (⟨v,hv⟩ : L.ker)
  rw [h'.fderiv, fderiv_const_apply, zero_apply, hzero] at hc
  exact hc

theorem tangent_iff {V : PolyField (Fin m)} {x : Space m} (hx : x ∈ S.source) :
    Tangent V S.source x ↔ value V x ∈ S.plane x := by
  refine ⟨fun h => ?_, fun hv g hg he => S.annihilates hx hv hg he⟩
  change fderiv ℝ (equations S.polys) x (value V x) = 0
  funext i
  rw [deriv_equations]
  have hp := polynomial_deriv (S.polys i) x
  simpa only [hp.fderiv, Pi.zero_apply] using h _ hp.differentiableAt fun y hy => congrFun (S.zero y hy) i

theorem plane_mono (T : Patch m D') (h : S.source ⊆ T.source) {x : Space m} (hx : x ∈ S.source) :
    S.plane x ≤ T.plane x := by
  intro v hv
  change fderiv ℝ (equations T.polys) x v = 0
  funext i
  rw [deriv_equations]
  have hp := polynomial_deriv (T.polys i) x
  simpa only [hp.fderiv, Pi.zero_apply] using
    S.annihilates hx hv hp.differentiableAt fun y hy => congrFun (T.zero y (h hy)) i

theorem dim {x : Space m} (hx : x ∈ S.source) :
    S.r + Module.finrank ℝ (S.plane x) = m := by
  let L := (fderiv ℝ (equations S.polys) x).toLinearMap
  have hL : L.range = ⊤ := LinearMap.range_eq_top.mpr (S.rank x hx)
  have h := L.finrank_range_add_finrank_ker
  rw [hL, finrank_top] at h
  change Module.finrank ℝ (Fin S.r → ℝ) + Module.finrank ℝ (S.plane x) = Module.finrank ℝ (Fin m → ℝ) at h
  simpa using h

theorem locClosed : IsLocallyClosed S.source := by
  let Z := {x | equations S.polys x = 0}
  let O := interior (Zᶜ ∪ S.source)
  refine ⟨O,Z,isOpen_interior,isClosed_eq (smooth_equations S.polys).continuous continuous_const,?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨mem_interior_iff_mem_nhds.mpr ?_, S.zero x hx⟩
    exact (S.local_eq x hx).mono fun y hy => or_iff_not_imp_left.mpr (by simpa [Z] using hy)
  · rintro ⟨hx,hz⟩
    exact (interior_subset hx).resolve_left (not_not.mpr hz)

end Patch
end
end SharpLN.SmoothSA
