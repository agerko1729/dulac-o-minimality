module

public import SharpLN.SmoothChartTangent

@[expose] public section

/-!
# Passing closed tangent inequalities to frontier pieces

The matrix need only be continuous on the containing
compact set. The original piece must have a finite sign
budget, but the receiving piece can be arbitrary.
-/

namespace SharpLN.SmoothSA

open FiberDescent Set Filter Function
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem velocity_mem {S : Set X} {p : X × X} (h : p ∈ velocities S) : p.1 ∈ S := by
  obtain ⟨_,he,_,hm⟩ := h
  exact he ▸ hm.self_of_nhds

theorem velocity_map (L : X →L[ℝ] Y) {S : Set X} {T : Set Y} (h : MapsTo L S T) :
    MapsTo (Prod.map L L) (velocities S) (velocities T) := by
  rintro p ⟨g,hg,hd,hm⟩
  exact ⟨L ∘ g,congrArg L hg,L.hasFDerivAt.comp_hasDerivAt 0 hd,hm.mono fun _ ht => h ht⟩

variable {m q k D : ℕ} {S T K : Set (E m)} {a : ℕ → ℕ}

theorem euclidean_velocities (ha : SmoothCover a) (hq : QE) (hs : SignBudget coords S D) :
    velocities (closure S) ⊆ closure (velocities S) := by
  let e := EuclideanSpace.equiv (Fin m) ℝ
  let U := e.symm ⁻¹' S
  have hu : SA (· ∈ U) := by
    obtain ⟨p,hp,hd,h⟩ := hs
    exact ⟨D,p,hp,hd,fun x y ht => h (e.symm x) (e.symm y) ht⟩
  have he : MapsTo e (closure S) (closure U) := by
    exact closure_minimal (fun x hx => subset_closure (show e x ∈ U by simpa [U] using hx))
      (isClosed_closure.preimage e.continuous)
  have he' := velocity_map e.toContinuousLinearMap he
  have hf := velocity_map e.symm.toContinuousLinearMap (show MapsTo e.symm U S from fun _ hx => hx)
  have hf' : MapsTo (Prod.map e.symm e.symm) (closure (velocities U)) (closure (velocities S)) :=
    closure_minimal (fun _ hx => subset_closure (hf hx))
      (isClosed_closure.preimage (e.symm.continuous.prodMap e.symm.continuous))
  rintro ⟨x,v⟩ h
  exact hf' (velocities_closure ha hq hu (he' h))

theorem transfer_inequality (ha : SmoothCover a) (hq : QE) (hs : SignBudget coords S D)
    (ht : T ⊆ closure S) (hS : S ⊆ K) (hT : T ⊆ K) {B : E m → E m →L[ℝ] E q}
    (hB : ContinuousOn B K) {f g : E q → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ p ∈ velocities S, f (B p.1 p.2) ≤ g (B p.1 p.2)) :
    ∀ p ∈ velocities T, f (B p.1 p.2) ≤ g (B p.1 p.2) := by
  intro p hp
  have hv := euclidean_velocities ha hq hs (velocities_mono ht hp)
  have : NeBot (𝓝[velocities S] p) := mem_closure_iff_nhdsWithin_neBot.mp hv
  have h' : ContinuousWithinAt (B ∘ Prod.fst) (velocities S) p :=
    (hB _ (hT (velocity_mem hp))).comp continuous_fst.continuousWithinAt (fun _ hv => hS (velocity_mem hv))
  have hl := (h'.clm_apply continuous_snd.continuousWithinAt).tendsto
  exact le_of_tendsto_of_tendsto ((hf.tendsto _).comp hl) ((hg.tendsto _).comp hl)
    (Filter.mem_of_superset self_mem_nhdsWithin h)

theorem initial_angle {b η : ℝ} {p : Piece m k} (d : Presentation q b η D p) :
    ∀ u ∈ velocities p.source, b * ‖d.B u.1 u.2‖ ≤ ‖d.L (d.B u.1 u.2)‖ := by
  rintro ⟨x,v⟩ hv
  obtain ⟨c⟩ := d.charts ⟨x,velocity_mem hv⟩
  obtain ⟨w,hw⟩ := c.velocity_image hv
  rw [← hw]
  exact c.angle w

theorem frontier_angle {b η : ℝ} {p : Piece m k} (ha : SmoothCover a) (hq : QE)
    (d : Presentation q b η D p) (ht : T ⊆ closure p.source) :
    ∀ u ∈ velocities T, b * ‖d.B u.1 u.2‖ ≤ ‖d.L (d.B u.1 u.2)‖ :=
  transfer_inequality ha hq d.piece_cost ht d.included
    (ht.trans (closure_minimal d.included d.compact.isClosed)) d.continuous_B
    (continuous_const.mul continuous_norm) d.L.continuous.norm (initial_angle d)

end
end SharpLN.SmoothSA
