module

public import SharpLN.ExponentialBoxes
public import SharpLN.ExpCrossingBounds

/-!
# Unbounded polynomial tests on independent blocks

The base support may be open or unbounded. Choose the
scale of each free coordinate after taking a finite
sample in a continuous image of the tested product.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Presentation

noncomputable section

open LN Annular Set

variable {n L B a D F b f d : ℕ} {r : Bool} {W H S : Set (RealSpace n)}
  {E V : ℕ → ℕ} {X : Type*} [TopologicalSpace X]

theorem Panels.image_bound (hp : ∀ R : ℝ, 0 < R → Panels L B a r W H R)
    (hb : BoxBound r E) (hs : Signs S D) (hn : n ≤ B) (hl : n*L ≤ B) (hw : S ⊆ W)
    (w : RealSpace n → X) (hc : Continuous w) :
    ENat.card (ConnectedComponents (w '' (S ∩ H))) ≤ (a * (D+B+3)^E B : ℕ) := by
  classical
  apply ExpCrossing.component_exhaustion
  intro s h
  choose y hy he using fun i : s => h i.prop
  let R := 1 + ∑ i : s, ‖y i‖
  have hR : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hy' (i : s) (j : Fin n) : |y i j| < R := by
    change ‖y i j‖ < R
    exact ((norm_le_pi_norm _ _).trans (Finset.single_le_sum (fun i _ => norm_nonneg (y i))
      (Finset.mem_univ i))).trans_lt (lt_add_of_pos_left _ zero_lt_one)
  obtain ⟨T, hT, hvalid, hlift⟩ := hp R hR
  let U (P : T) := P.val.part S
  let u (P : T) (x : U P) := w (P.val.point x.val.val)
  let Z := ⋃ P, range (u P)
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro x hx
    let i : s := ⟨x, hx⟩
    obtain ⟨P, hP, z, hz, hz', he'⟩ := hlift (y i) (hy i).2 (hy' i)
    let t : U ⟨P, hP⟩ := ⟨⟨z, hz⟩, he'.symm ▸ (hy i).1, hz'⟩
    exact mem_iUnion_of_mem ⟨P, hP⟩ ⟨t, (congrArg w he').trans (he i)⟩
  · intro x hx
    obtain ⟨P, y, rfl⟩ := mem_iUnion.mp hx
    exact ⟨P.val.point y.val.val, ⟨y.prop.1, hvalid _ P.prop _ y.val.prop y.prop.2 (hw y.prop.1)⟩, rfl⟩
  · let v (P : T) (x : U P) : Z := ⟨u P x, mem_iUnion_of_mem P (mem_range_self _)⟩
    have hv (P : T) : Continuous (v P) := (hc.comp (P.val.continuous.comp continuous_subtype_val)).subtype_mk _
    have hcov (x : Z) : ∃ P, x ∈ range (v P) := by
      obtain ⟨P, y, he⟩ := mem_iUnion.mp x.prop
      exact ⟨P, y, Subtype.ext he⟩
    refine (FiberDescent.components_of_cover v hv hcov (fun P => P.val.bound S hb hs hn hl)).trans
      (Nat.cast_le.mpr ?_)
    exact Nat.mul_le_mul_right _ (by simpa using hT)

theorem BlockProduct.tested_image (h : BlockProduct MarginBlocks n W H b f d)
    (hv : Charts.Counts V) (he : ProductEstimate E)
    (hn : n ≤ F) (hb : b ≤ F) (hf : f ≤ F) (hs : Signs S D) (hw : S ⊆ W)
    (w : RealSpace n → X) (hc : Continuous w) :
    ENat.card (ConnectedComponents (w '' (S ∩ H))) ≤
      (panelCount V F * (D+panelBudget V F+3)^boxExponent E (panelBudget V F) : ℕ) := by
  have ht := panel_bounds V hn
  have hp (R : ℝ) (hR : 0 < R) :=
    (h.panels (mixed_panels hv) hn hf hR).mono (show (Charts.budget V F)^b ≤ panelCount V F from
      Nat.pow_le_pow_right (by have := Charts.budget_ge V F; omega) hb)
  exact Panels.image_bound hp (exponential_boxes he) hs ht.2.2.1 ht.2.2.2 hw w hc

end

end SharpLN.Presentation
