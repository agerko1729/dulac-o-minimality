module

public import SharpLN.VerticalCells
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-!
# Contractibility of recursive cells

A vertical cell has a continuous section. Interpolating to its
height keeps the base fixed and stays inside the interval fiber.
Thus projection onto the base is a homotopy equivalence.
-/

set_option autoImplicit false

noncomputable section

open Set SharpLN.LN SharpLN.Filtration
open scoped unitInterval

namespace SharpPeriods.Boxes

variable {n : ℕ} {S : Set (RealSpace (n+1))} {B : Set (RealSpace n)}

private theorem continuous_snoc {T : Type*} [TopologicalSpace T] {x : T → RealSpace n} {y : T → ℝ}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => (Fin.snoc (x t) (y t) : RealSpace (n+1))) := by
  apply continuous_pi
  refine Fin.lastCases ?_ (fun j => ?_)
  · simpa only [Fin.snoc_last] using hy
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp hx

theorem above_equivalence (h : Above B S) : Nonempty (ContinuousMap.HomotopyEquiv S B) := by
  obtain ⟨f, hf, hmem⟩ := h.exists_section
  have hf' : Continuous (fun x : B => f x.val) := continuousOn_iff_continuous_domRestrict.mp hf
  let p : C(S, B) := ⟨fun z => ⟨Fin.init z.val, h.base z.prop⟩,
    (continuous_pi (fun i => (continuous_apply i.castSucc).comp continuous_subtype_val)).subtype_mk _⟩
  let g : C(B, S) := ⟨fun x => ⟨Fin.snoc x.val (f x.val), hmem _ x.prop⟩,
    (continuous_snoc continuous_subtype_val hf').subtype_mk _⟩
  have he : p.comp g = ContinuousMap.id B := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change Fin.init (Fin.snoc x.val (f x.val) : RealSpace (n+1)) = x.val
    exact Fin.init_snoc _ _
  let v (z : S) := z.val (Fin.last n)
  let w (t : I × S) := (1 - (t.1 : ℝ)) * f (p t.2).val + (t.1 : ℝ) * v t.2
  have hw : Continuous w := by
    have hv : Continuous v := (continuous_apply _).comp continuous_subtype_val
    have ht : Continuous (fun t : I × S => (t.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).mul (hf'.comp (p.continuous.comp continuous_snd))).add
      (ht.mul (hv.comp continuous_snd))
  have hs (t : I × S) : Fin.snoc (p t.2).val (w t) ∈ S := by
    have hz : Fin.snoc (p t.2).val (v t.2) ∈ S := by
      change Fin.snoc (Fin.init t.2.val) (t.2.val (Fin.last n)) ∈ S
      rw [Fin.snoc_init_self]
      exact t.2.prop
    exact (h.fiber (p t.2).val).convex (hmem _ (p t.2).prop) hz
      (sub_nonneg.mpr t.1.prop.2) t.1.prop.1 (sub_add_cancel 1 (t.1 : ℝ))
  refine ⟨⟨p, g, ⟨?_⟩, by rw [he]⟩⟩
  refine {
    toFun := fun t => ⟨Fin.snoc (p t.2).val (w t), hs t⟩
    continuous_toFun :=
      (continuous_snoc (continuous_subtype_val.comp (p.continuous.comp continuous_snd)) hw).subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_ }
  · intro z
    apply Subtype.ext
    change (Fin.snoc (p z).val (w (0,z)) : RealSpace (n+1)) = Fin.snoc (p z).val (f (p z).val)
    simp [w]
  · intro z
    apply Subtype.ext
    change Fin.snoc (Fin.init z.val) (w (1,z)) = z.val
    simp [w, v]

theorem cell_contractible {X : Set (RealSpace n)} (h : IsCell X) : ContractibleSpace X := by
  induction h with
  | start =>
    have : Nonempty (univ : Set (RealSpace 0)) := ⟨⟨0, mem_univ _⟩⟩
    infer_instance
  | graph _ hf ih =>
    obtain ⟨e⟩ := above_equivalence (.graph hf)
    exact e.contractibleSpace_iff.mpr ih
  | between _ hl hu ho ih =>
    obtain ⟨e⟩ := above_equivalence (.between hl hu ho)
    exact e.contractibleSpace_iff.mpr ih

theorem cell_pathConnected {X : Set (RealSpace n)} (h : IsCell X) : IsPathConnected X := by
  have := cell_contractible h
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

end SharpPeriods.Boxes
