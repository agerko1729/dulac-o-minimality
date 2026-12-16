module

public import DulacOmin.EndpointsShorten
public import Dulac.Dynamics.Collar

@[expose] public section

/-!
# Moving transverse sections by fixed amounts of time

The time translations of the two sections preserve transversality.
The proof uses uniqueness and analytic dependence in the time
windows of `EndpointsWindow`, based on Alex Gerko's
[Dulac.GermFlow](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Dulac/Flow/GermAlong.lean).
-/

noncomputable section
open Set Function Filter Topology Dulac Hilbert16.Interior.Bridge
namespace DulacOmin.Transport

variable {T : Set Atom} {X : Plane → Plane} {p q : Plane} {a : ℝ}

/-- An analytic solution meeting an equilibrium is constant from then on. -/
theorem Arc.nonstationary {γ : ℝ → Plane} (h : Arc X p q a γ) (hq : X q ≠ 0)
    {t : ℝ} (ht : t ∈ Icc 0 a) : X (γ t) ≠ 0 := by
  intro he
  rcases ht.2.eq_or_lt with rfl | ht'
  · exact hq (h.finish ▸ he)
  have hh := h.cut ht.1 (sub_pos.mpr ht') (by linarith : t+(a-t) ≤ a)
  have hg : Arc X (γ t) (γ t) (a-t) (fun _ => γ t) :=
    ⟨sub_pos.mpr ht',rfl,rfl,fun s _ =>
      ⟨by rw [he]; exact hasDerivAt_const _ _,(h.run _ ht).2⟩⟩
  have heq := hh.endpoint hg
  rw [add_sub_cancel,h.finish] at heq
  exact hq (heq.symm ▸ he)

private theorem det_map (L : Plane →L[ℝ] Plane) (v w : Plane) :
    det (L v) (L w) = det (L (1,0)) (L (0,1)) * det v w := by
  have hh (z : Plane) : L z = z.1 • L (1,0) + z.2 • L (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  rw [hh v,hh w]
  simp [det]
  ring

theorem Window.advance_field (A : Window T X p a) (ha : 0 < a) :
    fderiv ℝ A.advance p (X p) = X (A.advance p) := by
  let γ := fun t => A.flow (p,t)
  have hb : 0 < A.b := ha.trans A.more
  have h : Arc X p (γ A.b) A.b γ := ⟨hb,A.start _ A.base,rfl,A.run _ A.base⟩
  have h₀ : HasDerivAt γ (X p) 0 := h.start ▸ (h.run _ (left_mem_Icc.mpr hb.le)).1
  have h₁ : HasDerivAt (fun s => γ (s+a)) (X (A.advance p)) 0 := by
    have hd : HasDerivAt γ (X (A.advance p)) (0+a) := by
      rw [zero_add]
      exact (h.run _ ⟨ha.le,A.more.le⟩).1
    exact hd.comp_add_const 0 a
  have h₂ := (A.advance_analytic ha.le A.base).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 h₀ h.start.symm
  have he : A.advance ∘ γ =ᶠ[𝓝[≥] (0:ℝ)] fun s => γ (s+a) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr A.more)),
      nhdsWithin_le_nhds (h₀.continuousAt (A.isOpen.mem_nhds (h.start.symm ▸ A.base)))]
      with t ht hu hv
    exact (A.arc ha hv).endpoint (h.cut ht ha (le_sub_iff_add_le.mp hu.le))
  exact (uniqueDiffOn_Ici _ _ self_mem_Ici).eq_deriv _ h₂.hasDerivWithinAt
    (h₁.hasDerivWithinAt.congr_of_eventuallyEq_of_mem he self_mem_Ici)

theorem Window.advance_transverse {i : ℝ → Plane} (A : Window T X (i 0) a)
    (ha : 0 < a) (hi : AnalyticAt ℝ i 0) (htr : det (X (i 0)) (deriv i 0) ≠ 0) :
    det (X (A.advance (i 0))) (deriv (A.advance ∘ i) 0) ≠ 0 := by
  let j := A.advance ∘ i
  have hj : AnalyticAt ℝ j 0 := (A.advance_analytic ha.le A.base).comp hi
  have hr := (A.arc ha A.base).reverse
  obtain ⟨B⟩ := hr.start ▸ analytic_window (T := T) ha.le hr.run
  have he : B.advance ∘ j =ᶠ[𝓝 (0:ℝ)] i := by
    filter_upwards [hi.continuousAt (A.isOpen.mem_nhds A.base),
      hj.continuousAt (B.isOpen.mem_nhds B.base)] with t ht ht'
    exact (B.arc ha ht').endpoint (A.arc ha ht).reverse
  let L := fderiv ℝ B.advance (j 0)
  have hL : L (deriv j 0) = deriv i 0 :=
    ((B.advance_analytic ha.le B.base).differentiableAt.hasFDerivAt.comp_hasDerivAt
      0 hj.differentiableAt.hasDerivAt).unique (hi.differentiableAt.hasDerivAt.congr_of_eventuallyEq he)
  have hX : L (X (j 0)) = X (i 0) := by
    have hB : B.advance (j 0) = i 0 := he.eq_of_nhds
    have hv : L (-X (j 0)) = -X (B.advance (j 0)) := B.advance_field ha
    rwa [hB,map_neg,neg_inj] at hv
  intro hn
  apply htr
  change det (X (j 0)) (deriv j 0) = 0 at hn
  rw [← hL,← hX,det_map,hn,mul_zero]

end DulacOmin.Transport
