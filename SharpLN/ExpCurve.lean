module

public import SharpLN.ExpDeterminant
public import SharpLN.TransverseLevel
public import SharpLN.SignCovers

/-!
# Bounding transverse crossings using one fewer exponential

The nonsingular locus of the first equations is selected
by the determinant of the augmented system. On this locus
the exponential ratio is a local coordinate. A fixed
ratio contributes at most one point per component.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Rectangle.Curve

noncomputable section

open Set Function Morse

variable {B n r d N : ℕ} {T : Rectangle B} {g : Fin r → T.states → ℝ}
  (hn : T.dim = n+1) (H : T.states → R n) (v w : T.states → ℝ)
  (hg : ∀ i, T.test B (g i)) (hH : ∀ i, T.Algebra g d (fun z => H z i))
  (hv : T.test B v) (hw : T.test B w)

def energy (z : T.states) := ∑ i, (H z i)^2

theorem energy_nonneg (z : T.states) : 0 ≤ energy H z := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_zero (z : T.states) : energy H z = 0 ↔ H z = 0 := by
  simp only [energy, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (H z i)),
    Finset.mem_univ, forall_const, sq_eq_zero_iff, funext_iff, Pi.zero_apply]

def jac (z : T.states) := (matrix hn H v w z).det^2

def nonsingular := {z ∈ T.box | 0 < jac hn H v w z}

def cost (B d : ℕ) := 2*(B*(d+4*B))

include hg hH hv hw in
theorem jac_degree : T.Algebra g (cost B d) (jac hn H v w) :=
  (determinant_degree hg hn H v w hH hv hw).sq

include hH in
theorem energy_degree : T.Algebra g (cost B d) (energy H) := by
  have he : T.Algebra g (2*d) (energy H) := Algebra.sum Finset.univ (fun i _ => (hH i).sq)
  apply he.mono
  have ht : d+4*B ≤ B*(d+4*B) := by
    simpa using Nat.mul_le_mul_right (d+4*B) (show 1 ≤ B by have := T.chain.format_ge; omega)
  unfold cost
  omega

include hg hH hv hw in
theorem nonsingular_iff {z : T.states} (hz : z ∈ T.box) :
    z ∈ nonsingular hn H v w ↔ Injective (fderiv ℝ (map H v w) z) := by
  rw [nonsingular, mem_ofPred_eq, and_iff_right hz, jac, sq_pos_iff, det_iff hg hn H v w hH hv hw hz]

include hg hH hv hw in
theorem partial_inverse {z : T.states} (hz : z ∈ nonsingular hn H v w) :
    ∃ e : OpenPartialHomeomorph T.states (R n × ℝ), z ∈ e.source ∧ ⇑e = map H v w := by
  let L := fderiv ℝ (map H v w) z
  have hi : Injective L := (nonsingular_iff hn H v w hg hH hv hw hz.1).mp hz
  have he : Module.finrank ℝ T.states = Module.finrank ℝ (R n × ℝ) := by
    simp [states, hn]
  have hs : Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  let E := (LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  have ht : HasStrictFDerivAt (map H v w) (E : T.states →L[ℝ] R n × ℝ) z :=
    strict hg H v w hH hv hw hz.1
  exact ⟨ht.toOpenPartialHomeomorph _, ht.mem_toOpenPartialHomeomorph_source, rfl⟩

include hg hH hv hw in
theorem count (hb : RegularBound B r (cost B d + 2*B + 2*B) N) :
    {z ∈ nonsingular hn H v w | map H v w z = (0, 1)}.encard ≤ (N : ℕ∞) := by
  let S := nonsingular hn H v w
  let X := ExpCrossing.locus S (map H v w) 0
  let Y := {z : T.box | energy H z.val = 0 ∧ 0 < jac hn H v w z.val}
  have hE := energy_degree H hH
  have hJ := jac_degree hn H v w hg hH hv hw
  have hY : ENat.card (ConnectedComponents Y) ≤ (N : ℕ∞) :=
    Algebra.level hg hE hJ (fun _ _ => energy_nonneg H _) hb
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    filter_upwards [(box_open _ _).mem_nhds hz.1, (hJ.diff hg hz.1).continuousAt.eventually_const_lt hz.2]
      with y hy hh
    exact ⟨hy, hh⟩
  have hc : ContinuousOn (map H v w) S := fun _ hz =>
    (strict hg H v w hH hv hw hz.1).hasFDerivAt.continuousAt.continuousWithinAt
  have ha := ExpCrossing.fiber_le_components ho hc 0 1
    (fun _ hz => partial_inverse hn H v w hg hH hv hw hz.1)
  let p (y : Y) : X := ⟨y.val.val, ⟨y.val.prop, y.prop.2⟩, (energy_zero H _).mp y.prop.1⟩
  have hp : Continuous p := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hs : Surjective p := fun x =>
    ⟨⟨⟨x.val, x.prop.1.1⟩, (energy_zero H _).mpr x.prop.2, x.prop.1.2⟩, rfl⟩
  refine ha.trans ?_
  have ht := FiberDescent.components_of_cover (fun _ : Unit => p) (fun _ => hp)
    (fun x => ⟨(), hs x⟩) (fun _ => hY)
  simpa using ht

end

end SharpLN.Annular.Rectangle.Curve
