module

public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

/-!
# Variation of the endpoint along a straight base path (Theorem 3.1)

In the application, `X` is the field with the velocity fixed at its
initial value, and `Y` is a horizontal coordinate field. Starting
at `z + s • Y z` changes the velocity, giving the field `X - s • Y`.
The bracket needs to vanish only on the path at `s = 0`.
-/

namespace SharpLN.PathVariation

open Set Filter Topology

set_option autoImplicit false

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniqueness for the inhomogeneous linear variation equation. -/
theorem variation_unique (X Y : E → E) (w V : ℝ → E) (K : ℝ)
    (hw : ∀ t ∈ Icc 0 1, HasDerivAt w (X (w t)) t)
    (hY : ∀ t ∈ Icc 0 1, DifferentiableAt ℝ Y (w t))
    (hcomm : ∀ t ∈ Icc 0 1, VectorField.lieBracket ℝ X Y (w t) = 0)
    (hK : ∀ t ∈ Icc 0 1, ‖fderiv ℝ X (w t)‖ ≤ K)
    (hV : ∀ t ∈ Icc 0 1, HasDerivAt V (fderiv ℝ X (w t) (V t) - Y (w t)) t)
    (h0 : V 0 = Y (w 0)) :
    ∀ t ∈ Icc 0 1, V t = (1-t) • Y (w t) := by
  let F := fun t => V t - (1-t) • Y (w t)
  have hF : ∀ t ∈ Icc 0 1, HasDerivAt F (fderiv ℝ X (w t) (F t)) t := by
    intro t ht
    have hc : fderiv ℝ Y (w t) (X (w t)) = fderiv ℝ X (w t) (Y (w t)) :=
      sub_eq_zero.mp (hcomm t ht)
    have hd := (hY t ht).hasFDerivAt.comp_hasDerivAt t (hw t ht)
    rw [hc] at hd
    have hs := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul hd
    have hv := (hV t ht).sub hs
    have he : fderiv ℝ X (w t) (V t) - Y (w t) -
        ((1-t) • fderiv ℝ X (w t) (Y (w t)) + (0-1 : ℝ) • Y (w t)) =
        fderiv ℝ X (w t) (F t) := by
      simp only [F, map_sub, map_smul, zero_sub, neg_one_smul]
      abel
    rw [← he]
    exact hv
  have hzero : ∀ t ∈ Icc 0 1, F t = 0 := by
    apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
      (f' := fun t => fderiv ℝ X (w t) (F t))
    · exact fun t ht => (hF t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hF t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt
    · simp [F, h0]
    · intro t ht
      exact ((fderiv ℝ X (w t)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hK t ⟨ht.1, ht.2.le⟩) (norm_nonneg _))
  exact fun t ht => sub_eq_zero.mp (hzero t ht)

private theorem along_first {W : ℝ × ℝ → E} {s t : ℝ}
    (hW : DifferentiableAt ℝ W (s,t)) :
    HasDerivAt (fun r => W (r,t)) (fderiv ℝ W (s,t) (1,0)) s :=
  hW.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))

private theorem along_second {W : ℝ × ℝ → E} {s t : ℝ}
    (hW : DifferentiableAt ℝ W (s,t)) :
    HasDerivAt (fun r => W (s,r)) (fderiv ℝ W (s,t) (0,1)) t :=
  hW.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

/-- Parameter derivative of the path family at zero displacement. -/
def variation (W : ℝ × ℝ → E) (t : ℝ) : E := fderiv ℝ W (0,t) (1,0)

/-- Differentiating the equation in the displacement parameter gives the
inhomogeneous term `-Y`. Only the field equation near zero displacement
is needed. No bracket assumption is used at this stage. -/
theorem variation_equation (X Y : E → E) (W : ℝ × ℝ → E) (t : ℝ)
    (hW : ContDiffAt ℝ 2 W (0,t))
    (hX : DifferentiableAt ℝ X (W (0,t))) (hY : DifferentiableAt ℝ Y (W (0,t)))
    (heq : (fun s => fderiv ℝ W (s,t) (0,1)) =ᶠ[𝓝 0]
      (fun s => X (W (s,t)) - s • Y (W (s,t)))) :
    HasDerivAt (variation W) (fderiv ℝ X (W (0,t)) (variation W t) - Y (W (0,t))) t := by
  have hd := along_first (hW.differentiableAt (by norm_num))
  have hxd := hX.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have hyd := hY.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have ht := hxd.sub ((hasDerivAt_id (0 : ℝ)).smul hyd)
  have ht' : HasDerivAt (fun s => fderiv ℝ W (s,t) (0,1))
      (fderiv ℝ X (W (0,t)) (variation W t) - Y (W (0,t))) 0 := by
    simpa [variation] using ht.congr_of_eventuallyEq heq
  have hdW : DifferentiableAt ℝ (fderiv ℝ W) (0,t) :=
    (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hst := (along_first hdW).clm_apply (hasDerivAt_const (0 : ℝ) ((0,1) : ℝ × ℝ))
  have hts := (along_second hdW).clm_apply (hasDerivAt_const t ((1,0) : ℝ × ℝ))
  have hsym := hW.isSymmSndFDerivAt (by simp) (0,1) (1,0)
  simp only [map_zero, add_zero] at hst hts
  rw [hsym, hst.unique ht'] at hts
  exact hts

/-- A smooth family with the stated varying initial condition and
velocity has zero endpoint derivative in the displacement parameter. -/
theorem endpoint_deriv (X Y : E → E) (W : ℝ × ℝ → E) (z : E) (K : ℝ)
    (hW : ∀ t ∈ Icc 0 1, ContDiffAt ℝ 2 W (0,t))
    (hX : ∀ t ∈ Icc 0 1, DifferentiableAt ℝ X (W (0,t)))
    (hY : ∀ t ∈ Icc 0 1, DifferentiableAt ℝ Y (W (0,t)))
    (hinit : (fun s => W (s,0)) =ᶠ[𝓝 0] (fun s => z + s • Y z))
    (heq : ∀ t ∈ Icc 0 1, (fun s => fderiv ℝ W (s,t) (0,1)) =ᶠ[𝓝 0]
      (fun s => X (W (s,t)) - s • Y (W (s,t))))
    (hcomm : ∀ t ∈ Icc 0 1, VectorField.lieBracket ℝ X Y (W (0,t)) = 0)
    (hK : ∀ t ∈ Icc 0 1, ‖fderiv ℝ X (W (0,t))‖ ≤ K) :
    HasDerivAt (fun s => W (s,1)) 0 0 := by
  let w := fun t => W (0,t)
  have hw : ∀ t ∈ Icc 0 1, HasDerivAt w (X (w t)) t := by
    intro t ht
    have he : fderiv ℝ W (0,t) (0,1) = X (w t) := by
      simpa [w] using (heq t ht).eq_of_nhds
    rw [← he]
    exact along_second ((hW t ht).differentiableAt (by norm_num))
  have hw0 : w 0 = z := by simpa [w] using hinit.eq_of_nhds
  have hi : HasDerivAt (fun s => W (s,0)) (Y z) 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const (Y z))
    simpa using hd.congr_of_eventuallyEq hinit
  have h0 : variation W 0 = Y (w 0) := by
    rw [hw0]
    exact (along_first ((hW 0 (by simp)).differentiableAt (by norm_num))).unique hi
  have hf := variation_unique X Y w (variation W) K hw hY hcomm hK
    (fun t ht => variation_equation X Y W t (hW t ht) (hX t ht) (hY t ht) (heq t ht)) h0
  have h1 : fderiv ℝ W (0,1) (1,0) = 0 := by simpa [variation] using hf 1 (by simp)
  rw [← h1]
  exact along_first ((hW 1 (by simp)).differentiableAt (by norm_num))

variable {F G ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Two fields induced by constant directions on a parametrized graph
commute along the graph. Neither field needs to preserve other graphs. -/
theorem bracket_on_graph (g : F → E) (X Y : E → E) (u v x : F)
    (hg : ContDiffAt ℝ 2 g x) (hX : DifferentiableAt ℝ X (g x))
    (hY : DifferentiableAt ℝ Y (g x))
    (hu : (fun z => fderiv ℝ g z u) =ᶠ[𝓝 x] (X ∘ g))
    (hv : (fun z => fderiv ℝ g z v) =ᶠ[𝓝 x] (Y ∘ g)) :
    VectorField.lieBracket ℝ X Y (g x) = 0 := by
  have hd := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hxu := (hdg.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).unique
    ((hX.hasFDerivAt.comp x hd).congr_of_eventuallyEq hu)
  have hyv := (hdg.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).unique
    ((hY.hasFDerivAt.comp x hd).congr_of_eventuallyEq hv)
  have h₁ : fderiv ℝ (fderiv ℝ g) x v u = fderiv ℝ X (g x) (Y (g x)) := by
    have h := DFunLike.congr_fun hxu v
    simpa [hv.eq_of_nhds] using h
  have h₂ : fderiv ℝ (fderiv ℝ g) x u v = fderiv ℝ Y (g x) (X (g x)) := by
    have h := DFunLike.congr_fun hyv u
    simpa [hu.eq_of_nhds] using h
  apply sub_eq_zero.mpr
  exact h₂.symm.trans ((hg.isSymmSndFDerivAt (by simp) u v).trans h₁)

/-- Evaluate the derivative of a projected endpoint map on the direction
used to construct the family. The hypothesis on `W` is `endpoint_deriv`. -/
theorem endpoint_kills (W : ℝ × ℝ → E) (H : E → F) (π : E →L[ℝ] F) (z v : E)
    (hd : DifferentiableAt ℝ H z)
    (he : (fun s => H (z + s • v)) =ᶠ[𝓝 (0 : ℝ)] (fun s => π (W (s,1))))
    (hp : HasDerivAt (fun s => W (s,1)) 0 0) :
    fderiv ℝ H z v = 0 := by
  have hs : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa only [one_smul, zero_add, id_eq] using
      (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hh : HasFDerivAt H (fderiv ℝ H z) (z + (0 : ℝ) • v) := by simpa using hd.hasFDerivAt
  have hv := hh.comp_hasDerivAt (0 : ℝ) hs
  have hπ := π.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
  simpa using hv.unique (hπ.congr_of_eventuallyEq he)

/-- Decompose an ambient tangent vector into its horizontal lift and vertical part. -/
theorem frame_split (P : E →ₗ[ℝ] F) (v : E × F) :
    v = (v.1, P v.1) + (0, v.2 - P v.1) := by
  ext <;> simp

/-- The factorization `dH=(d_y H)(dy-P dx)` follows from vanishing on
the lifted horizontal basis. It is a pointwise identity on ambient tangents. -/
theorem frame_factor (b : Module.Basis ι ℝ E) (D : (E × F) →ₗ[ℝ] G) (P : E →ₗ[ℝ] F)
    (hb : ∀ i, D (b i, P (b i)) = 0) (v : E × F) :
    D v = D (0, v.2 - P v.1) := by
  have hh : D.comp (LinearMap.id.prod P) = 0 := b.ext hb
  have hv : D (v.1, P v.1) = 0 := DFunLike.congr_fun hh v.1
  calc
    D v = D ((v.1, P v.1) + (0, v.2 - P v.1)) := congrArg D (frame_split P v)
    _ = _ := by rw [map_add, hv, zero_add]

/-- Injectivity of the test differential on horizontal lifts implies
injectivity of the contact map on every tangent annihilated by the tests. -/
theorem contact_injOn (Q : (E × F) →ₗ[ℝ] G) (P : E →ₗ[ℝ] F)
    (hreg : Function.Injective (fun x => Q (x,P x))) :
    InjOn (fun v : E × F => v.2 - P v.1) {v | Q v = 0} := by
  intro v hv w hw he
  change v.2 - P v.1 = w.2 - P w.1 at he
  have hh : Q (v.1, P v.1) + Q (0, v.2 - P v.1) =
      Q (w.1, P w.1) + Q (0, w.2 - P w.1) := by
    rw [← map_add, ← frame_split P v, ← map_add, ← frame_split P w]
    exact hv.trans hw.symm
  rw [he] at hh
  have h1 : v.1 = w.1 := hreg (add_right_cancel hh)
  rw [h1] at he
  exact Prod.ext h1 (sub_left_inj.mp he)

end

end SharpLN.PathVariation
