module

public import DulacOmin.ResolutionIntegral

@[expose] public section

/-!
# A varying first integral excludes strict Lyapunov functions

On a nearby level, minimize a function having a strict minimum at
the marked point. The minimizing point is interior and different
from the marked point. Its derivative along the field vanishes.
This avoids invoking a stability theorem for nodes.

The compact sphere estimate follows Alex Gerko's
[`Hilbert16/SmallSublevels.lean`](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Hilbert16/SmallSublevels.lean).
-/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface
namespace DulacOmin.Resolution

/-- A continuous first integral which is constant on no open subset. -/
structure Varying (Y : Plane → Plane) (K : Set Plane) (F : Plane → ℝ) : Prop where
  openK : IsOpen K
  analytic : AnalyticOnNhd ℝ Y K
  cont : ContinuousOn F K
  changes : ∀ x ∈ K, ∃ᶠ y in 𝓝 x, F y ≠ F x
  per : ∀ {x y}, Runs Y K x y → F x = F y

namespace Varying

variable {Y : Plane → Plane} {K : Set Plane} {F : Plane → ℝ}

theorem tangent (h : Varying Y K F) {σ : ℝ → Plane} {t : ℝ}
    (hs : ContDiffAt ℝ 1 σ t) (hm : σ t ∈ K) (hc : ∀ᶠ s in 𝓝 t, F (σ s) = F (σ t)) :
    det (Y (σ t)) (deriv σ t) = 0 := by
  by_contra hn
  have he := transversal_map h.openK h.analytic h.per hs hm hn
  have hp : {F (σ t)} ∈ map (F ∘ σ) (𝓝 t) := hc
  rw [he] at hp
  change ∀ᶠ y in 𝓝 (σ t), F y = F (σ t) at hp
  exact (h.changes _ hm) (hp.mono fun _ h => not_not.mpr h)

theorem local_curve (h : Varying Y K F) {x : Plane} (hx : x ∈ K) :
    ∃ u : ℝ → Plane, u 0 = x ∧ HasDerivAt u (Y x) 0 ∧ ∀ᶠ s in 𝓝 (0:ℝ), F (u s) = F x := by
  let H := fun w : ℝ × Plane => Y w.2
  have ha : AnalyticAt ℝ H (0,x) := (h.analytic _ hx).comp_of_eq analyticAt_snd rfl
  obtain ⟨flow,W,hW,δ,hδ,hf⟩ := GermFlow.analytic_local ha
  let u := fun s => flow ((0,x),s)
  obtain ⟨h₀,hflow⟩ := hf _ (mem_of_mem_nhds hW)
  change u 0 = x at h₀
  have hd (s) (hs : s ∈ Ioo (-δ) δ) : HasDerivAt u (Y (u s)) s := (hflow s hs).2
  have hd₀ := hd 0 ⟨neg_neg_of_pos hδ,hδ⟩
  rw [h₀] at hd₀
  have hp : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt u (Y (u s)) s ∧ u s ∈ K := by
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hδ) hδ,
      hd₀.continuousAt (h.openK.mem_nhds (h₀.symm ▸ hx))] with s hs hm
    exact ⟨hd s hs,hm⟩
  obtain ⟨a,b,hab,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hp
  have hc {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s < t) : F (u s) = F (u t) :=
    h.per (Cone.subarc (u := u) hst fun _ hv => hI ⟨hs.1.trans_le hv.1,hv.2.trans_lt ht.2⟩)
  refine ⟨u,h₀,hd₀,?_⟩
  filter_upwards [Ioo_mem_nhds hab.1 hab.2] with s hs
  rw [← h₀]
  rcases lt_trichotomy s 0 with hl | rfl | hl
  · exact hc hs hab hl
  · rfl
  exact (hc hab hs hl).symm

theorem stationary (h : Varying Y K F) (hz : 0 ∈ K) {g : Plane → ℝ}
    (hg : Differentiable ℝ g) (hmin : ∀ x ≠ 0, g 0 < g x) {U : Set Plane} (hu : U ∈ 𝓝 0) :
    ∃ x ∈ U, x ≠ 0 ∧ fderiv ℝ g x (Y x) = 0 := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem hu (h.openK.mem_nhds hz))
  let B := Metric.closedBall (0:Plane) r
  have hb : ∀ᶠ x in 𝓝 (0:Plane), ∀ y ∈ Metric.sphere 0 r, g x < g y := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro y hy
    have hn : y ≠ 0 := by rintro rfl; exact hr.ne (dist_self (0:Plane) ▸ Metric.mem_sphere.mp hy)
    exact (hg.continuous.comp continuous_fst).continuousAt.eventually_lt
      (hg.continuous.comp continuous_snd).continuousAt (hmin y hn)
  obtain ⟨x,hx,hxb,hval⟩ := ((h.changes _ hz).and_eventually
    ((show ∀ᶠ y in 𝓝 (0:Plane), y ∈ B from Metric.closedBall_mem_nhds _ hr).and hb)).exists
  let L := B ∩ F ⁻¹' {F x}
  have hL : IsCompact L := (isCompact_closedBall _ _).of_isClosed_subset
    ((h.cont.mono (fun _ hz => (hsub hz).2)).preimage_isClosed_of_isClosed
      Metric.isClosed_closedBall isClosed_singleton) inter_subset_left
  have hxL : x ∈ L := ⟨hxb,rfl⟩
  obtain ⟨z,hz,hm⟩ := hL.exists_isMinOn ⟨x,hxL⟩ hg.continuous.continuousOn
  have hn : z ≠ 0 := fun he => hx (he ▸ (show F x = F z from hz.2.symm))
  have hball : z ∈ Metric.ball 0 r := by
    rcases (Metric.mem_closedBall.mp hz.1).eq_or_lt with he | hl
    · exact ((hval z (Metric.mem_sphere.mpr he)).not_ge (hm hxL)).elim
    exact Metric.mem_ball.mpr hl
  obtain ⟨u,h₀,hd,hnear⟩ := h.local_curve (hsub hz.1).2
  have hg' : IsLocalMin (g ∘ u) 0 := by
    filter_upwards [hd.continuousAt (Metric.isOpen_ball.mem_nhds (h₀.symm ▸ hball)),hnear] with s hs he
    change g (u 0) ≤ g (u s)
    rw [h₀]
    exact hm ⟨Metric.ball_subset_closedBall hs,he.trans hz.2⟩
  exact ⟨z,(hsub hz.1).1,hn,hg'.hasDerivAt_eq_zero
    ((hg z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm)⟩

end Varying
end DulacOmin.Resolution
