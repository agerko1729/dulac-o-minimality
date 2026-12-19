module

public import SharpPfaffian.Geometry.Continuation

@[expose] public section

/-!
# Holding the other state coordinates fixed

At a point of local independence the row agrees locally
with its restriction to the coordinate line. Analyticity
on that line is enough for one-variable continuation.
-/

namespace SharpLN.Triangular

open LN Presentation Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n p : ℕ} (i : Fin n) {r : RealSpace n → RealSpace p} {x y : RealSpace n}

def coordinateLine (i : Fin n) (x : RealSpace n) (t : ℝ) : RealSpace n :=
  fun j => if j = i then t else x j

theorem coordinateLine_self (x : RealSpace n) : coordinateLine i x (x i) = x := by
  ext j
  by_cases he : j = i <;> simp [coordinateLine,he]

theorem analytic_line (x : RealSpace n) (u : ℝ) : AnalyticAt ℝ (coordinateLine i x) u := by
  apply analyticAt_pi_iff.mpr
  intro j
  by_cases he : j = i
  · simp only [coordinateLine,ite_eq_left he]; exact analyticAt_id
  · simp only [coordinateLine,ite_eq_right he]; exact analyticAt_const

/-- Restriction of an analytic row to a coordinate line. -/
theorem analytic_restrict (hr : AnalyticAt ℝ r x) :
    AnalyticAt ℝ (r ∘ coordinateLine i x) (x i) := by
  have hh : AnalyticAt ℝ r (coordinateLine i x (x i)) := by rwa [coordinateLine_self]
  exact hh.comp (analytic_line i x (x i))

def independentAt (i : Fin n) (r : RealSpace n → RealSpace p) (x : RealSpace n) : Prop :=
  ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ z ∈ V, y i = z i → r y = r z

theorem continuation_of_line (hr : AnalyticAt ℝ (r ∘ coordinateLine i x) (x i))
    (hs : independentAt i r x) : Continuation (fun y => y i) r x x := by
  obtain ⟨V,hV,he⟩ := hs
  let g := r ∘ coordinateLine i x
  have ht : Tendsto (fun y : RealSpace n => coordinateLine i x (y i)) (𝓝 x) (𝓝 x) := by
    have hc := (analytic_line i x (x i)).continuousAt.tendsto.comp ((continuous_apply i).tendsto x)
    rw [coordinateLine_self] at hc
    exact hc
  have h : r =ᶠ[𝓝 x] g ∘ (fun y => y i) := by
    filter_upwards [hV,ht hV] with z hz hz'
    exact he _ hz _ hz' (by simp [coordinateLine])
  obtain ⟨a,ha,hg⟩ := hr.exists_ball_analyticOnNhd
  exact ⟨_,g,Metric.isOpen_ball,(convex_ball _ _).isPreconnected,Metric.mem_ball_self ha,
    Metric.mem_ball_self ha,hg,h,h⟩

theorem one_value {U : Set (RealSpace n)} (ho : IsOpen U)
    (ha : ∀ z ∈ U, AnalyticAt ℝ (r ∘ coordinateLine i z) (z i))
    (hi : ∀ z ∈ U, independentAt i r z) (hx : x ∈ U) (hy : y ∈ connectedComponentIn U x)
    (he : x i = y i) : r x = r y :=
  (Continuation.of_component (continuous_apply i) (isOpenMap_eval i) ho
    (fun z hz => continuation_of_line i (ha z hz) (hi z hz)) hx hy).eq he

end
end SharpLN.Triangular
