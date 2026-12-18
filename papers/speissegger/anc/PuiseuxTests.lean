module
public import PuiseuxPowers
public import Speissegger.Terminal.State

/-! Transport from the ultrafilter to the filter of selected encoded tests.
The composition argument uses the bounded-graph construction of
Speissegger.Prepare.trace_compact, now on the full phase patch. -/
@[expose] public section
noncomputable section
open Set Filter Topology Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Puiseux.Test
open Hilbert16.Projection
set_option autoImplicit false

variable {I ι : Type} [Fintype ι] {U : Generic I} {f g : Point I → ℝ}

theorem equal (h : Track U f) (k : Track U g) (e : f =ᶠ[U.filter] g) :
    f =ᶠ[U.tested] g := by
  obtain ⟨T,ht⟩ := h.pair k
  exact ⟨T.restrict (ht.fst.eq ht.snd) e, fun _ hx => hx.2.2⟩

theorem diff (h : Track U f) (k : Track U g) : Track U (fun z => f z - g z) := by
  obtain ⟨T,ht⟩ := h.pair k
  exact ⟨T,ht.fst.sub ht.snd⟩

theorem vector {F : Point I → ι → ℝ} (h : ∀ i, Track U (fun z => F z i)) :
    Track U F := by
  choose T hT using h
  have each (i) : ∀ᶠ z in U.tested, z ∈ (T i).set := ⟨T i,fun _ h => h⟩
  obtain ⟨J,hJ⟩ := U.patch (eventually_all.mpr each)
  exact ⟨J,Known.pi J.decides.yes fun i => (hT i).restrict J.decides.yes fun p x h => hJ p x h i⟩

theorem compose {F : Point I → ι → ℝ} {p : ι → ℝ} {G : (ι → ℝ) → ℝ}
    (hf : Track U F) (hl : Tendsto F U.tested (𝓝 p)) (hg : AnalyticAt ℝ G p) :
    Track U (G ∘ F) := by
  obtain ⟨r,hr,hg'⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  let s := r/2
  have hs : 0 < s := half_pos hr
  have ha : AnalyticOnNhd ℝ G (Metric.closedBall p s) := fun _ h =>
    hg' (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp h).trans_lt (half_lt_self hr)))
  let q := fun i (z : ι → ℝ) => s^2 - (z i - p i)^2
  have hq (i z) : AnalyticAt ℝ (q i) z :=
    analyticAt_const.sub ((((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt z).sub analyticAt_const).pow 2)
  have hp : Known (fun _ : I => Metric.ball p s) (fun _ => G) := by
    refine Known.boundedGraph q hq ?_ (isCompact_closedBall _ _) Metric.ball_subset_closedBall G ha
    intro x
    rw [Metric.mem_ball,dist_pi_lt_iff hs]
    refine forall_congr' fun i => ?_
    rw [Real.dist_eq]
    change |x i-p i| < s ↔ 0 < s^2-(x i-p i)^2
    rw [sub_pos,← sq_abs (x i-p i),sq_lt_sq₀ (abs_nonneg _) hs.le]
  obtain ⟨T,hT⟩ := hf
  obtain ⟨J,hJ⟩ := U.patch (hl.eventually (Metric.ball_mem_nhds p hs))
  let K := T.inter J
  exact ⟨K,(hT.restrict K.decides.yes (fun _ _ h => ⟨h.1,h.2.1⟩)).compose hp
    (fun a x h => hJ a x ⟨h.1,h.2.2⟩)⟩

theorem pair {p q : ℝ} {A : ℝ × ℝ → ℝ} (hf : Track U f) (hg : Track U g)
    (hl : Tendsto f U.tested (𝓝 p)) (hk : Tendsto g U.tested (𝓝 q)) (ha : AnalyticAt ℝ A (p,q)) :
    Track U (fun z => A (f z,g z)) := by
  let V := fun z => ![f z,g z]
  let R := ![p,q]
  have hv : Track U V := vector (by intro i; fin_cases i; exact hf; exact hg)
  have hr : Tendsto V U.tested (𝓝 R) :=
    tendsto_pi_nhds.mpr (by intro i; fin_cases i; exact hl; exact hk)
  let v : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  exact compose hv hr (ha.comp_of_eq (((v 0).analyticAt R).prod ((v 1).analyticAt R)) rfl)

def side (C : Clock U) := C.τ ∘ project

theorem lift_side (C : Clock U) (hc : Tendsto C.τ U.base (𝓝[>] 0)) :
    Tendsto (side C) U.tested (𝓝[>] 0) := hc.comp U.from_base

theorem power (C : Clock U) (a : ℚ) : RealExpr U (H a ∘ C.τ) :=
  (C.expr_offset.absPower a).congr (C.abs_eq.mono fun _ h => congrArg (H a) h.symm)

theorem powers (C : Clock U) (a : ℚ) : Track U (fun z => H a (side C z)) :=
  (power C a).trace.track

end Speissegger.Puiseux.Test
