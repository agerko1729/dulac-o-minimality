module

public import SharpLN.SmoothForward
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Simultaneous estimates for derivatives on a narrow cone

Apply the scalar mean value theorem between the parameters
t and 2t. Each coordinate satisfies the desired derivative
estimate arbitrarily close to zero. Semialgebraicity of the
first derivative relation makes these estimates simultaneous.
-/

namespace SharpLN.SmoothSA

open Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {m D n : ℕ} (c : Fin n → Patch m D) (i : Fin m) (h : QE)
  {f : ℝ → Space m} (hf : ∀ j, ∀ x ∈ (c j).source, f (x i) = x)
  (ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ j, ∃ x ∈ (c j).source, x i = t)

include h hf ht in
theorem forward_deriv : ∀ᶠ t in 𝓝[>] (0 : ℝ), Forward c i t (deriv f t) := by
  filter_upwards [forward_exists c i h ht] with t hv
  obtain ⟨v,hv⟩ := hv
  rwa [(forward_derivative c i hf hv).deriv]

private theorem near_slope {a b z u ε t : ℝ} (ht : 0 < t)
    (ha : |a - (z + t*u)| < ε*t) (hb : |b - (z + 2*t*u)| < ε*(2*t)) :
    |(b-a)/(2*t-t) - u| < 3*ε := by
  rw [show 2*t-t=t by ring,abs_lt]
  obtain ⟨ha,ha'⟩ := abs_lt.mp ha
  obtain ⟨hb,hb'⟩ := abs_lt.mp hb
  have hl : u-3*ε < (b-a)/t := (lt_div_iff₀ ht).mpr (by nlinarith only [ha',hb])
  have hr : (b-a)/t < u+3*ε := (div_lt_iff₀ ht).mpr (by nlinarith only [ha,hb'])
  constructor <;> linarith

include h hf ht in
theorem near_deriv (j : Fin m) {z u ε : ℝ}
    (hx : ∀ᶠ t in 𝓝[>] (0 : ℝ), |f t j - (z+t*u)| < ε*t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), |deriv f t j - u| < 3*ε := by
  have hp : SA (fun v : Space m => |v j - u| < 3*ε) := by
    simpa using ((Expr.const (3*ε)).leAbs ((Expr.var j).sub (Expr.const u))).not
  have hq := forward_filter c i h hp
  have hd := forward_deriv c i h hf ht
  have hm : ∃ᶠ t in 𝓝[>] (0 : ℝ), ∃ v, Forward c i t v ∧ |v j - u| < 3*ε := by
    by_contra hh
    have hn := not_frequently.mp hh
    obtain ⟨r,hr,hB⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hd.and (hx.and hn))
    change 0 < r at hr
    let t := r / 3
    have ht' : 0 < t := by unfold t; linarith
    have h₂ : t < 2*t := by linarith
    have h₃ : 2*t < r := by unfold t; linarith
    have hsub : Icc t (2*t) ⊆ Ioo 0 r := fun _ h' => ⟨ht'.trans_le h'.1, h'.2.trans_lt h₃⟩
    have hD (w : ℝ) (hw : w ∈ Icc t (2*t)) : HasDerivAt (fun a => f a j) (deriv f w j) w :=
      hasDerivAt_pi.mp (forward_derivative c i hf (hB (hsub hw)).1) j
    obtain ⟨s,hs,hs'⟩ := exists_hasDerivAt_eq_slope (fun a => f a j) (fun a => deriv f a j) h₂
      (fun w hw => (hD w hw).continuousAt.continuousWithinAt)
      (fun w hw => hD w (Ioo_subset_Icc_self hw))
    have h' := hB (hsub (Ioo_subset_Icc_self hs))
    refine h'.2.2 ⟨deriv f s,h'.1,?_⟩
    rw [hs']
    exact near_slope ht' (hB ⟨ht',h₂.trans h₃⟩).2.1 (hB ⟨ht'.trans h₂,h₃⟩).2.1
  filter_upwards [hq.right_germ hm] with t ht
  obtain ⟨v,hv,hv'⟩ := ht
  rwa [(forward_derivative c i hf hv).deriv]

end
end SharpLN.SmoothSA
