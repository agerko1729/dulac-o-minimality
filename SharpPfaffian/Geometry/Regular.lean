module

public import SharpPfaffian.Geometry.Model

@[expose] public section

/-!
# Regular graph blocks on open restrictions

The derivative rule in row `i` is required only where the first
`i+1` states have their solution values. For a scalar equation,
this is exactly the part of the graph in the given open set.
The discrepancy exists over its whole projection.
-/

namespace SharpLN.Triangular

open LN Presentation Set Filter Function
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {p n : ℕ}

structure Regular (W : Set (RealSpace (p+n))) (g : RealSpace p → RealSpace n)
    (q : Fin n → RealSpace (p+n) → RealSpace p →L[ℝ] ℝ) : Prop where
  open_set : IsOpen W
  solution : ∀ x ∈ W, ContDiffAt ℝ 1 g (project (left p n) x)
  rule : ∀ i x, x ∈ W → ContDiffAt ℝ 1 (q i) x
  equation : ∀ i x, x ∈ W →
    (∀ j ≤ i, project (right p n) x j = g (project (left p n) x) j) →
    fderiv ℝ (fun z => g z i) (project (left p n) x) = q i x

namespace Regular

variable {W : Set (RealSpace (p+n))} {g : RealSpace p → RealSpace n}
  {q : Fin n → RealSpace (p+n) → RealSpace p →L[ℝ] ℝ}

def defect (g : RealSpace p → RealSpace n) (x : RealSpace (p+n)) : RealSpace (p+n) :=
  join (0,project (right p n) x - g (project (left p n) x))

def contact (q : Fin n → RealSpace (p+n) → RealSpace p →L[ℝ] ℝ) (i : Fin n) (x : RealSpace (p+n)) :
    RealSpace (p+n) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (right p n i) - (q i x).comp (linearProject (left p n))

def rows (q : Fin n → RealSpace (p+n) → RealSpace p →L[ℝ] ℝ) :
    Fin (p+n) → RealSpace (p+n) → RealSpace (p+n) →L[ℝ] ℝ :=
  Fin.append (fun _ _ => 0) (contact q)

def reset (g : RealSpace p → RealSpace n) (i : Fin n) (x : RealSpace (p+n)) :=
  x - truncate ((right p n i).val+1) (defect g x)

theorem defect_left (x) (i : Fin p) : defect g x (Fin.castAdd n i) = 0 :=
  congrFun (left_join _ _) i

theorem defect_right (x) (i : Fin n) :
    defect g x (Fin.natAdd p i) = x (right p n i) - g (project (left p n) x) i :=
  congrFun (right_join _ _) i

theorem reset_left (i : Fin n) (x : RealSpace (p+n)) :
    project (left p n) (reset g i x) = project (left p n) x := by
  funext j
  change x _ - truncate _ (defect g x) (Fin.castAdd n j) = x _
  simp [truncate,defect_left]

theorem reset_right (i : Fin n) (x : RealSpace (p+n)) (j : Fin n) (hj : j ≤ i) :
    project (right p n) (reset g i x) j = g (project (left p n) x) j := by
  have hi : (Fin.natAdd p j).val < (right p n i).val + 1 := Nat.lt_succ_of_le (Nat.add_le_add_left hj p)
  change x (right p n j) - truncate _ (defect g x) (Fin.natAdd p j) = _
  rw [truncate,ite_eq_left hi,defect_right,sub_sub_cancel]

variable (h : Regular W g q)

include h in
theorem smooth {x} (hx : x ∈ W) : ContDiffAt ℝ 1 (defect g) x := by
  refine contDiffAt_pi.mpr (Fin.addCases (fun i => ?_) (fun i => ?_))
  · simp only [defect_left]; exact contDiffAt_const
  · simp only [defect_right]
    exact (ContinuousLinearMap.proj (R := ℝ) (right p n i)).contDiff.contDiffAt.sub
      ((contDiffAt_pi.mp (h.solution _ hx) i).comp x (linearProject _).contDiff.contDiffAt)

include h in
theorem contact_smooth (i : Fin n) {x} (hx : x ∈ W) : ContDiffAt ℝ 1 (contact q i) x :=
  contDiffAt_const.sub ((h.rule i x hx).clm_comp contDiffAt_const)

include h in
theorem derivative (i : Fin n) {x} (hx : x ∈ W) (hr : reset g i x ∈ W) :
    fderiv ℝ (fun z => defect g z (Fin.natAdd p i)) x = contact q i (reset g i x) := by
  have he := h.equation i _ hr (fun j hj => by rw [reset_left]; exact reset_right i x j hj)
  rw [reset_left] at he
  have hd := ((contDiffAt_pi.mp (h.solution _ hx) i).differentiableAt one_ne_zero).hasFDerivAt
  rw [he] at hd
  simp only [defect_right]
  exact ((ContinuousLinearMap.proj (R := ℝ) (right p n i)).hasFDerivAt.sub
    (hd.comp x (linearProject _).hasFDerivAt)).fderiv

include h in
theorem error (i : Fin n) {x} (hx : x ∈ W) (hz : truncate ((right p n i).val+1) (defect g x) = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x,
      ‖fderiv ℝ (fun z => defect g z (Fin.natAdd p i)) y - contact q i y‖ ≤
        M * ‖truncate ((right p n i).val+1) (defect g y)‖ := by
  have he : reset g i x = x := by rw [reset,hz,sub_zero]
  have hc : ContinuousAt (reset g i) x := by
    apply continuousAt_id.sub
    refine continuousAt_pi.mpr fun j => ?_
    by_cases hj : j.val < (right p n i).val+1
    · simpa only [truncate,ite_eq_left hj] using (contDiffAt_pi.mp (h.smooth hx) j).continuousAt
    · simp only [truncate,ite_eq_right hj]; exact continuousAt_const
  have ht : Tendsto (reset g i) (𝓝 x) (𝓝 x) := by simpa only [he] using hc.tendsto
  obtain ⟨M,U,hU,hl⟩ := (h.contact_smooth i hx).exists_lipschitzOnWith
  refine ⟨M,M.property,?_⟩
  have hV := inter_mem (h.open_set.mem_nhds hx) hU
  filter_upwards [hV,ht.eventually hV] with y hy hr
  rw [h.derivative i hy.1 hr.1]
  have hh := hl.dist_le_mul _ hr.2 _ hy.2
  rw [dist_eq_norm,dist_eq_norm] at hh
  have he' : ‖reset g i y - y‖ = ‖truncate ((right p n i).val+1) (defect g y)‖ := by
    rw [norm_sub_rev,reset,sub_sub_cancel]
  rwa [he'] at hh

def model : Model W where
  f := defect g
  row := rows q
  smooth _ hx := h.smooth hx
  continuous := by
    refine Fin.addCases (fun i _ _ => ?_) (fun i x hx => ?_)
    · simp only [rows,Fin.append_left]; exact continuousAt_const
    · simp only [rows,Fin.append_right]; exact (h.contact_smooth i hx).continuousAt
  error := by
    refine Fin.addCases (fun i _ _ _ => ?_) (fun i x hx hz => ?_)
    · exact ⟨0,le_rfl,Eventually.of_forall fun _ => by simp [rows,defect_left]⟩
    · simp only [rows,Fin.append_right]
      exact h.error i hx hz

theorem model_locus : h.model.locus (p+n) =
    {x | project (right p n) x = g (project (left p n) x)} := by
  rw [Model.locus_all]
  ext x
  change defect g x = 0 ↔ _
  constructor
  · intro he; apply sub_eq_zero.mp
    exact (right_join (0 : RealSpace p) _).symm.trans (congrArg (project (right p n)) he)
  · intro he
    change project (right p n) x = _ at he
    rw [defect,he,sub_self]
    exact funext (Fin.addCases (fun i => Fin.append_left _ _ i) (fun i => Fin.append_right _ _ i))

end Regular
end
end SharpLN.Triangular
