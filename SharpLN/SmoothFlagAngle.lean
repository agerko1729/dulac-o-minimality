module

public import SharpLN.SmoothExtendRay
public import SharpLN.SmoothLayerSelector

@[expose] public section

/-!
# Tangent angles along a word of cuts

The tangent killed by all active gradients is
contained in the tangent for every prefix. Apply
the separation test on its entire line to control
the loss from each new projection.
-/

namespace SharpLN.SmoothSA.Flags

open Set Function FiberDescent Degree Ordinary
open scoped InnerProductSpace

noncomputable section

set_option autoImplicit false

variable {m k q D n : ℕ} {b η : ℝ} {p : Piece m k} {ι : Type} [DecidableEq ι]
    {c : Presentation q b η D p} {P : Patch m D} {C : ℕ → Finset (E k)}
    {f : ι → Pol m} {age : ι → ℕ} {d : Finset ι → Finset ι → E k}

theorem snoc_rays (u : Word age (n+1)) :
    u.ray d = Fin.snoc ((u.take (Nat.le_succ n)).ray d) (u.ray d (Fin.last n)) := by
  funext i
  refine Fin.lastCases (by simp) (fun j => ?_) i
  rw [Fin.snoc_castSucc,u.take_ray]
  rfl

theorem Selector.angles (h : Selector c P C f age d) (hs : P.sourceE ⊆ p.source)
    (hp : ∀ j v, v ∈ C j → ‖v‖ = 1) (n : ℕ) (hn : n ≤ k) (u : Word age n)
    (x : Space m) (hx : x ∈ P.source) (hu : x ∈ u.closed (values f)) :
    LinearIndependent ℝ (u.ray d) ∧ (∀ i, u.ray d i ∈ C i.val) ∧
      ∀ w ∈ P.plane x, (∀ i ∈ u.active n, gradient (f i) x w = 0) →
        FlagRecursion.angle k n b * ‖coframe c x w‖ ≤ ‖project (u.ray d) (c.L (coframe c x w))‖ := by
  induction n with
  | zero =>
    refine ⟨linearIndependent_empty_type,fun i => i.elim0,fun w hw _ => ?_⟩
    have h₀ : previous (u.ray d) = ⊥ := by simp [previous]
    rw [FlagRecursion.angle_zero,project_eq,h₀,Submodule.starProjection_bot,zero_apply,sub_zero]
    exact P.inherits_angle c hs x hx w hw
  | succ n ih =>
    let U := u.take (Nat.le_succ n)
    let V := U.ray d
    let v := u.ray d (Fin.last n)
    have he : u.ray d = Fin.snoc V v := snoc_rays u
    obtain ⟨hi,hr,ha⟩ := ih (by omega) U (u.take_closed _ _ hu)
    obtain ⟨hv,hsep⟩ := h n hn u x hx hu
    have hactive : U.active n ⊆ u.active (n+1) := by
      rw [show U.active n = u.active n from u.take_active _ le_rfl]
      exact u.active_mono (by omega)
    have hvalid (w : Space m) (hw : w ∈ P.plane x) (hz : ∀ i ∈ u.active (n+1), gradient (f i) x w = 0) :
        FlagRecursion.angle k n b * ‖coframe c x w‖ ≤ ‖project V (c.L (coframe c x w))‖ :=
      ha w hw fun i h' => hz i (hactive h')
    have hv' : v ∉ previous V := by
      intro hh
      have h₀ : project V v = 0 := Submodule.starProjection_orthogonal_apply_eq_zero hh
      have hz : gap k n < ‖project V v - project V (c.L (coframe c x 0))‖ :=
        hsep V hr 0 (P.plane x).zero_mem (by simp) (by simp)
      rw [h₀,map_zero,map_zero,map_zero,sub_zero,norm_zero] at hz
      exact (gap_pos k n).not_gt hz
    rw [he]
    refine ⟨linearIndependent_finSnoc.mpr ⟨hi,hv'⟩,?_,?_⟩
    · intro i
      refine Fin.lastCases (by simpa using hv) (fun j => ?_) i
      simpa using hr j
    · intro w hw hz
      have he' (t : ℝ) : gap k n ≤ ‖project V v - t • project V (c.L (coframe c x w))‖ := by
        have hw' := (P.plane x).smul_mem t hw
        have hz' (i : ι) (h' : i ∈ u.active (n+1)) : gradient (f i) x (t • w) = 0 := by
          rw [map_smul,hz i h',smul_zero]
        have hh := hsep V hr _ hw' hz' (hvalid _ hw' hz')
        simpa only [map_smul] using hh.le
      have hh := add_projection V v _ (hp n v hv).le (gap_pos k n).le (hvalid w hw hz) he'
      rw [FlagRecursion.angle_succ]
      simpa only [gap,mul_assoc,mul_left_comm] using hh

end
end SharpLN.SmoothSA.Flags
