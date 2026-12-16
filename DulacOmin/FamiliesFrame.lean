module

public import DulacOmin.FamiliesCoordinates
public import DulacOmin.FamiliesScale
public import DulacOmin.EndpointsCompact

@[expose] public section

/-!
# A single frame works throughout an open product

This is the simple-real-spectrum argument in the main theorem of
*A common o-minimal structure for Dulac maps and first returns*.
The frame is adapted only to the derivative at the reference point.
No equilibrium or eigenvectors have to be tracked as the parameter moves.
-/

noncomputable section

open Set Function Filter Topology Dulac Dulac.Surface Hilbert16 Hilbert16.Assembly
open Hilbert16.Interior.Bridge

namespace DulacOmin.Cone

def SimpleReal (L : Plane →L[ℝ] Plane) :=
  ∃ (α β : ℝ) (v w : Plane), β < α ∧ v ≠ 0 ∧ w ≠ 0 ∧ L v = α • v ∧ L w = β • w

theorem eigen_frame {L : Plane →L[ℝ] Plane} {α β : ℝ} {v w : Plane}
    (hab : α ≠ β) (hv : v ≠ 0) (hw : w ≠ 0) (he : L v = α • v) (hf : L w = β • w) :
    ∃ e : Plane ≃L[ℝ] Plane, ∀ p, e.symm (L (e p)) = (α * p.1, β * p.2) := by
  let B := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
  have hi : Injective B := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x, y⟩ h
    change x • v + y • w = 0 at h
    have ha := congrArg L h
    have hb := congrArg (β • ·) h
    rw [map_add, map_smul, map_smul, he, hf, smul_smul, smul_smul, map_zero] at ha
    rw [smul_add, smul_smul, smul_smul, mul_comm β y, smul_zero] at hb
    have h₁ := add_right_cancel (ha.trans hb.symm)
    have h₂ : (x * (α - β)) • v = 0 := by
      rw [mul_sub, mul_comm x β, sub_smul, h₁, sub_self]
    have hx : x = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp h₂).resolve_right hv)).resolve_right
      (sub_ne_zero.mpr hab)
    rw [hx, zero_smul, zero_add] at h
    exact Prod.ext hx ((smul_eq_zero.mp h).resolve_right hw)
  let e := (LinearEquiv.ofBijective B.toLinearMap ⟨hi,
    LinearMap.surjective_of_injective (f := B.toLinearMap) hi⟩).toContinuousLinearEquiv
  have hform (x y : ℝ) : e (x, y) = x • v + y • w := rfl
  refine ⟨e, ?_⟩
  rintro ⟨x,y⟩
  apply e.injective
  rw [e.apply_symm_apply]
  simp [hform, he, hf, smul_smul, mul_comm]

theorem diagonalize {L : Plane →L[ℝ] Plane} (h : SimpleReal L) :
    ∃ (e : Plane ≃L[ℝ] Plane) (α β : ℝ), β < α ∧
      e.symm (L (e (1, 0))) = (α, 0) ∧ e.symm (L (e (0, 1))) = (0, β) := by
  obtain ⟨α, β, v, w, hab, hv, hw, he, hf⟩ := h
  obtain ⟨e, hd⟩ := eigen_frame hab.ne' hv hw he hf
  exact ⟨e, α, β, hab, by simpa using hd (1,0), by simpa using hd (0,1)⟩

variable {A : Type} {V : A × Plane → Plane} {H : Set (A × Plane)}

def frameRegion (e : Plane ≃L[ℝ] Plane) (H : Set (A × Plane)) :=
  {w : A × Plane | (w.1, e w.2) ∈ H}

theorem frame_iff (e : Plane ≃L[ℝ] Plane) (a : A) (x y : Plane) :
    (a, x, y) ∈ reach V H ↔ (a, e.symm x, e.symm y) ∈ reach (frameField e V) (frameRegion e H) := by
  constructor
  · rintro ⟨T, u, ht, hx, hy, hu⟩
    refine ⟨T, e.symm ∘ u, ht, congrArg e.symm hx, congrArg e.symm hy, ?_⟩
    intro t ht'
    obtain ⟨hd, hH, hn⟩ := hu t ht'
    change HasDerivAt (e.symm ∘ u) (e.symm (V (a, e (e.symm (u t))))) t ∧
      (a, e (e.symm (u t))) ∈ H ∧ e.symm (V (a, e (e.symm (u t)))) ≠ 0
    rw [e.apply_symm_apply]
    exact ⟨e.symm.hasFDerivAt.comp_hasDerivAt t hd, hH,
      fun h => hn (e.symm.injective (h.trans (map_zero e.symm).symm))⟩
  rintro ⟨T, u, ht, hx, hy, hu⟩
  refine ⟨T, e ∘ u, ht, (congrArg e hx).trans (e.apply_symm_apply x),
    (congrArg e hy).trans (e.apply_symm_apply y), ?_⟩
  intro t ht'
  obtain ⟨hd, hH, hn⟩ := hu t ht'
  exact ⟨(e.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv (e.apply_symm_apply _), hH,
    fun h => hn ((congrArg e.symm h).trans (map_zero e.symm))⟩

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem analytic_frame (ha : AnalyticOnNhd ℝ V univ) (e : Plane ≃L[ℝ] Plane) :
    AnalyticOnNhd ℝ (frameField e V) univ := fun _ _ =>
  (e.symm.analyticAt _).comp ((ha _ (mem_univ _)).comp
    (analyticAt_fst.prod ((e.analyticAt _).comp analyticAt_snd)))

theorem jac_frame (ha : AnalyticOnNhd ℝ V univ) (e : Plane ≃L[ℝ] Plane) (a : A) (z v : Plane) :
    jac (frameField e V) (a, z) v = e.symm (jac V (a, e z) (e v)) := by
  let f := fun x => V (a, x)
  have hf : AnalyticAt ℝ f (e z) := (ha _ (mem_univ _)).comp (analyticAt_const.prod analyticAt_id)
  rw [jac_eq (analytic_frame ha e _ (mem_univ _)), jac_eq (ha _ (mem_univ _))]
  exact DFunLike.congr_fun (e.symm.hasFDerivAt.comp z
    (hf.differentiableAt.hasFDerivAt.comp z e.hasFDerivAt)).fderiv v

variable [FiniteDimensional ℝ A] {T : Set Atom}

theorem neighborhood {x : A} {U : Set A} (h : U ∈ 𝓝 x) :
    ∃ W : Set A, x ∈ W ∧ IsOpen W ∧ Definable T W ∧ W ⊆ U := by
  obtain ⟨D, hm, _, _, hsub, ⟨c⟩⟩ := small_chart (T := T) h
  have hf : DefMap T D.U (fun _ => (0 : ℝ)) := c.graph (fun _ _ => analyticAt_const) (Code.const 0)
  exact ⟨D.U, hm, D.isOpen, hf.domain, subset_closure.trans hsub⟩

theorem frame_neighborhood (ha : AnalyticOnNhd ℝ V univ) {a : A} {o : Plane}
    (h : SimpleReal (jac V (a, o))) :
    ∃ (e : Plane ≃L[ℝ] Plane) (Λ : Set A) (U : Set Plane),
      a ∈ Λ ∧ IsOpen Λ ∧ Definable T Λ ∧ o ∈ U ∧ IsOpen U ∧ Definable T U ∧
      frameRegion e (Λ ×ˢ U) ⊆ gapLocus (frameField e V) := by
  obtain ⟨e, α, β, hab, h₁, h₂⟩ := diagonalize h
  let f := frameField e V
  have hm : (a, e.symm o) ∈ gapLocus f := by
    simp only [gapLocus, mem_ofPred_eq, f, jac_frame ha, e.apply_symm_apply, h₁, h₂]
    simpa using sub_pos.mpr hab
  let g := fun w : A × Plane => (w.1, e.symm w.2)
  have hc : Continuous g := continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)
  have hh : g ⁻¹' gapLocus f ∈ 𝓝 (a, o) :=
    hc.continuousAt ((gapLocus_open (analytic_frame ha e)).mem_nhds hm)
  obtain ⟨P, hP, Q, hQ, hpq⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨Λ, hla, hlo, hld, hl⟩ := neighborhood (T := T) hP
  obtain ⟨U, hua, huo, hud, hu⟩ := neighborhood (T := T) hQ
  refine ⟨e, Λ, U, hla, hlo, hld, hua, huo, hud, ?_⟩
  rintro ⟨b, x⟩ ⟨hb, hx⟩
  have ht : (b, e.symm (e x)) ∈ gapLocus f := hpq (show (b, e x) ∈ P ×ˢ Q from ⟨hl hb, hu hx⟩)
  simpa only [e.symm_apply_apply] using ht

end DulacOmin.Cone
