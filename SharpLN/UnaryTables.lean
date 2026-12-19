module

public import SharpLN.DefinableTables
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Definable compact tables on the line (§§8–9)

Both the compatible cover and the sharp individual cell estimate
are unconditional on the line. Three compact intervals suffice
to represent any connected cell, regardless of the input count.
-/

namespace SharpLN.Presentation

open LN Filtration Set TopologicalSpace

set_option autoImplicit false

noncomputable section

variable {R : Blocks} {F D N : ℕ}

private def interval (a b : ℝ) : Compact 1 :=
  ⟨Icc (fun _ => a) (fun _ => b), isCompact_Icc⟩

private theorem mem_interval (x : RealSpace 1) (a b : ℝ) :
    x ∈ interval a b ↔ x 0 ∈ Icc a b := by
  exact ⟨fun h => ⟨h.1 0, h.2 0⟩, fun h =>
    ⟨fun i => Fin.eq_zero i ▸ h.1, fun i => Fin.eq_zero i ▸ h.2⟩⟩

private theorem interval_test (a b : ℝ) :
    interval a b ∈ family (sources R) 1 1 intervalDegree :=
  subset_closure (polynomial_primitive _ (signs_box (fun _ : Fin 1 => a) (fun _ => b)))

theorem connected_table {X : Set (RealSpace 1)} (hX : IsConnected X) :
    table compress (sources R) 1 X 1 intervalDegree := by
  classical
  let f (x : RealSpace 1) := compress (x 0)
  have hf : Function.Injective f := by
    intro x y h
    funext i
    rw [Fin.eq_zero i]
    exact compress_strictMono.injective h
  let S := f '' X
  have hs : IsConnected S := hX.image _ (continuous_compress.comp (continuous_apply 0)).continuousOn
  have ha : BddBelow S := ⟨0, fun _ ⟨x, _, he⟩ => he ▸ (compress_mem (x 0)).1.le⟩
  have hb : BddAbove S := ⟨1, fun _ ⟨x, _, he⟩ => he ▸ (compress_mem (x 0)).2.le⟩
  let a := sInf S
  let b := sSup S
  let s : Finset (Compact 1) := {interval a b, interval a a, interval b b}
  have ht : s.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1)
  have hmem {x y : RealSpace 1} (h : ∀ K ∈ s, mapped compress x ∈ K ↔ mapped compress y ∈ K)
      (hx : x ∈ X) : y ∈ X := by
    have hi (c d : ℝ) (hcd : interval c d ∈ s) : f x ∈ Icc c d ↔ f y ∈ Icc c d :=
      (mem_interval _ _ _).symm.trans ((h _ hcd).trans (mem_interval _ _ _))
    have hxe : f x ∈ S := mem_image_of_mem _ hx
    have hy : f y ∈ Icc a b := (hi a b (by simp [s])).mp ⟨csInf_le ha hxe, le_csSup hb hxe⟩
    have he (c : ℝ) (hc : interval c c ∈ s) (hyc : f y = c) : y ∈ X := by
      have hh := (hi c c hc).mpr (show f y ∈ Icc c c by rw [hyc]; exact ⟨le_rfl, le_rfl⟩)
      exact hf ((le_antisymm hh.2 hh.1).trans hyc.symm) ▸ hx
    rcases hy.1.eq_or_lt with hy₁ | hy₁
    · exact he a (by simp [s]) hy₁.symm
    rcases hy.2.eq_or_lt with hy₂ | hy₂
    · exact he b (by simp [s]) hy₂
    obtain ⟨z, hz, hz'⟩ := hs.Ioo_csInf_csSup_subset ha hb ⟨hy₁, hy₂⟩
    exact hf hz' ▸ hz
  refine ⟨le_rfl, s, ht.trans (by decide), ?_, fun x y h => ⟨hmem h, hmem (fun K hK => (h K hK).symm)⟩⟩
  simp only [s, Finset.mem_insert, Finset.mem_singleton]
  rintro K (rfl | rfl | rfl) <;> exact interval_test _ _

/-- Degree one in family size, quadratic in the presentation
degree, and constant cost for each definable output. -/
theorem unary_definable_tables (X : Fin N → Set (RealSpace 1))
    (h : ∀ i, table compress (sources R) 1 (X i) F D) :
    ∃ m ≤ 8*(N*D)*D+1, ∃ P : Decomposition X m,
      ∀ i, definableTable R 1 (P.part i) 1 intervalDegree := by
  obtain ⟨m, hm, P, hp⟩ := table_cells compress_strictMono.monotone X h
  exact ⟨m, hm, P, fun i => ⟨⟨_, _, hp i _⟩, connected_table (P.connected i)⟩⟩

/-- The base case of the compact cover criterion. -/
theorem unary_cover {g : ℝ → ℝ} {A : Assignment} (hg : Monotone g)
    (s : Finset (Compact 1)) (hs : s.card ≤ D) (hK : ∀ K ∈ s, K ∈ family A 1 F D) :
    ∃ m ≤ (D+2)^4, Nonempty (TableCover (n := 0) A g s m 0 0) := by
  classical
  let e := Fintype.equivFin s
  let X (j : Fin (Fintype.card s)) := mapped g ⁻¹' ((e.symm j).val : Set (RealSpace 1))
  have hx : ∀ j, b₀ (X j) ≤ D := fun j => mapped_components hg (hK _ (e.symm j).property)
  obtain ⟨m, hm, C, _⟩ := Unary.cells_of_components X hx
  have he : Fintype.card s ≤ D := by simpa using hs
  have hd := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 8 he)
  refine ⟨m, hm.trans (by nlinarith [Nat.zero_le (D^3), Nat.zero_le (D^4)]),
    ⟨⟨C.part, C.covers, fun i => (C.connected i).2, ?_, ?_⟩⟩⟩
  · intro i K hK x hx y hy
    have hh := C.compatible i (e ⟨K,hK⟩)
    have he' : X (e ⟨K,hK⟩) = mapped g ⁻¹' (K : Set (RealSpace 1)) := by simp [X]
    rw [he'] at hh
    rcases hh with hh | hh
    · exact iff_of_true (hh hx) (hh hy)
    · exact iff_of_false (Set.disjoint_left.mp hh hx) (Set.disjoint_left.mp hh hy)
  · exact fun _ => ⟨le_rfl, ∅, by simp, by simp, fun x y _ => by rw [Subsingleton.elim x y]⟩

end

end SharpLN.Presentation
