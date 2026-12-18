module
public import PuiseuxMotion
public import PuiseuxProfile
public import Speissegger.Scalar.Slope

/-! A separated monomial package gives an actual sheet of scalar
endpoint rules. Its horizontal weights are shifted by the tilt. -/
@[expose] public section
noncomputable section
open Set Filter Topology Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Puiseux.Test
open Hilbert16.Projection
set_option autoImplicit false

open Diagonal

variable {S : Scalar.System} {U : Generic S.Index} (C : Clock U)

theorem annular_chart (hc : Tendsto C.τ U.base (𝓝[>] 0))
    (hr : Speissegger.Terminal.Regular S U) (hw : Track U (fun z => (field S z).2))
    (h : Annular U.filter (side C) ordinate (q C)) : Scalar.covered S U := by
  obtain ⟨b,σ,γ,hb,hs,hu,hh⟩ := h
  let D := frame C hc hb γ
  let V := tilted (side C) ordinate (q C) b γ
  have hv := (track_velocities C hc hb γ hr hw).2
  have hm := motions C hc hb γ hr
  rcases hh with hzero | ⟨ν,j,n,r,s,F,hF,hne,hl,he,hres⟩
  · apply hr.stationary_log D
    filter_upwards [equal hv (Track.const U 0) hzero,hm] with z hz h
    exact h.2.trans (by rw [hz,zero_mul])
  let m := mono (side C) (distTo C b σ)
  let w := fun i => r i + γ*s i
  let L := ν + γ*j
  let X := fun z i => m (r i) (s i) z
  change Tendsto X U.filter (𝓝 0) at hl
  have track (a b' : ℚ) : Track U (m a b') := tracked_mono C hc hb hs hu.1 a b'
  have ht : Tendsto X U.tested (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i => (track _ _).lift (tendsto_pi_nhds.mp hl i)
  have hx : Track U X := vector fun i => track (r i) (s i)
  have eqV : ∀ᶠ z in U.tested, V z = m ν j z * F (X z) :=
    equal hv ((track ν j).mul (compose hx ht hF)) he
  have hpow (i) : w i ≠ 0 ∨ s i ≠ 0 := by
    by_contra! h
    have h₀ : r i = 0 := by simpa [w,h.2] using h.1
    have hz := tendsto_pi_nhds.mp hl i
    simp only [X,m,mono,h₀,h.2,H_zero,mul_one,Pi.zero_apply] at hz
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hz)
  let J : S.Index → ℝ × (Fin n → ℝ) := fun _ => (0,1)
  let cur := fun z => joint w s (J z.1) (C.log z) (D.v z)
  let price := fun z => 1 * Real.exp ((L:ℝ)*C.log z+(j:ℝ)*D.v z)
  have hp := profile C hc hb hs hu.1 γ
  have eh : ∀ᶠ z in U.tested, price z = m ν j z ∧ cur z = (0,X z) := by
    filter_upwards [hp] with z hz
    constructor
    · exact (one_mul _).trans (hz ν j).symm
    · apply Prod.ext
      · rfl
      funext i
      exact (one_mul _).trans (hz (r i) (s i)).symm
  have hlim : Tendsto cur U.tested (𝓝 (0,0)) :=
    (tendsto_const_nhds.prodMk_nhds ht).congr' (eh.mono fun _ h => h.2.symm)
  have hprice : Track U price := (track ν j).congr (eh.mono fun _ h => h.1.symm)
  let G := fun z : ℝ × (Fin n → ℝ) => F z.2
  have hmotion : ∀ᶠ z in U.tested, speed D.v z (field S z) =
      price z * G (cur z) * speed C.log z (field S z) := by
    filter_upwards [hm,eh,eqV] with z hz h he
    rw [h.1,h.2]
    exact hz.2.trans (congrArg (fun a => a * speed C.log z (field S z)) he)
  obtain ⟨e,_,hframe⟩ := hr.frame D C
  have haG : AnalyticAt ℝ G (0,0) := hF.comp_of_eq analyticAt_snd rfl
  let A : Scalar.Sheet S U :=
    ⟨C.log,D.v,e,hframe,(C.log_deriv.and D.log_deriv).mono (fun _ h => ⟨h.1.1,h.2.1⟩),
      pack ℝ,n,0,J,w,s,hpow,hlim,G,haG,hne,
      fun _ => 1,.of_forall fun _ => one_pos,L,j,hprice,hmotion⟩
  rcases A.or_resonance with h | ⟨hl,hj,d,_,hd,i,hn,hb'⟩
  · exact h
  change j = 0 at hj
  change L = 0 at hl
  have hν : ν = 0 := by simpa [L,hj] using hl
  have hm₀ : ∀ᶠ z in U.tested, A.ratio z = F (X z) := by
    filter_upwards [eh] with z h
    change price z * G (cur z) = _
    rw [h.1,h.2]
    simp [m,mono,hν,hj,G]
  have heq : F 0 = (d:ℝ) :=
    tendsto_nhds_unique ((hF.continuousAt.tendsto.comp ht).mono_left U.tested_le)
      ((hd.congr' hm₀).mono_left U.tested_le)
  exfalso
  apply hres hν hj i hn
  rw [heq]
  change w i + s i * d = 0 at hb'
  exact_mod_cast hb'

end Speissegger.Puiseux.Test
