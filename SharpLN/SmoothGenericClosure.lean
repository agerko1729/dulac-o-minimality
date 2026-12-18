module

public import SharpLN.SmoothResidual

@[expose] public section

/-!
# Closure commutes with generic linear slices

Test all balls of radii 1/(n+1) around a countable dense
set of centers. Outside a meager exceptional set, the
projection of each restricted sign condition agrees with
its closure. This gives density inside every generic slice.
-/

namespace SharpLN.SmoothSA

open Set Filter Function
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {m k : ℕ} {a : ℕ → ℕ} {S : Set (Space m)}

theorem SA.generic_closure (hs : SA (· ∈ S)) (ha : SmoothCover a) (hq : QE)
    (L : Space m →L[ℝ] Space k) :
    ∀ᵇ y, closure S ∩ L ⁻¹' {y} ⊆ closure (S ∩ L ⁻¹' {y}) := by
  obtain ⟨A,hA,hd⟩ := TopologicalSpace.exists_countable_dense (Space m)
  let r (n : ℕ) := 1 / (n+1 : ℝ)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let T (x : Space m) (n : ℕ) := S ∩ Metric.ball x (r n)
  have h : ∀ᵇ y, ∀ c ∈ A, ∀ n, y ∈ closure (L '' T c n) → y ∈ L '' T c n := by
    refine (eventually_countable_ball hA).mpr fun c _ => eventually_countable_forall.mpr fun n => ?_
    have h' : SA (· ∈ T c n) := hs.and (SA.ball c (hr n))
    exact (h'.image_exprs hq (exprs_linear L)).residual_closure ha
  filter_upwards [h] with y hy
  rintro x ⟨hx,hxy⟩
  change L x = y at hxy
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨c,hc,hc'⟩ := Metric.mem_closure_iff.mp (hd x) _ (hr n)
  have hx' : x ∈ closure (T c n) := mem_closure_iff_frequently.mpr
    ((mem_closure_iff_frequently.mp hx).and_eventually (Metric.isOpen_ball.mem_nhds hc'))
  have hp : y ∈ closure (L '' T c n) := by
    rw [← hxy]
    have hh : T c n ⊆ L ⁻¹' closure (L '' T c n) := fun _ hz => subset_closure (mem_image_of_mem L hz)
    exact closure_minimal hh (isClosed_closure.preimage L.continuous) hx'
  obtain ⟨z,⟨hz,hz'⟩,hzy⟩ := hy c hc n hp
  refine ⟨z,⟨hz,hzy⟩,(dist_triangle _ c _).trans_lt ?_⟩
  change r n < ε/2 at hn
  change dist z c < r n at hz'
  rw [dist_comm c]
  linarith

end
end SharpLN.SmoothSA
