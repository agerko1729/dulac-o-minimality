module

public import SharpLN.DegreeLines
public import SharpLN.DegreeBranch

/-!
# Comparing the sides of matched boundary faces

Interior branches may be paired with themselves. Over a
regular face, branches on the same side have opposite
weight. On opposite sides they have the same weight.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree

open Set Filter
open scoped Topology

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} {w : X → ℤ} {x : X} {y : Y} {G : Set Y}

inductive Matched (G : Set Y) (y : Y) (s t : Set Y) (a b : ℤ) : Prop where
  | full : (∀ᶠ z in 𝓝[G] y, z ∈ s ∧ z ∈ t) → Matched G y s t a b
  | same : (∀ᶠ z in 𝓝[G] y, z ∈ s ↔ z ∈ t) → b = -a → Matched G y s t a b
  | other : (∀ᶠ z in 𝓝[G] y, z ∈ s ↔ z ∉ t) → b = a → Matched G y s t a b

open Classical in
theorem Matched.pair {s t : Set Y} {a b : ℤ} (h : Matched G y s t a b) :
    ∃ m, ∀ᶠ z in 𝓝[G] y, (if z ∈ s then a else 0) + (if z ∈ t then b else 0) = m := by
  cases h with
  | full he =>
    exact ⟨a+b,he.mono (fun z hz => by rw [ite_eq_left hz.1,ite_eq_left hz.2])⟩
  | same he hb =>
    refine ⟨0,he.mono (fun z hz => ?_)⟩
    by_cases h : z ∈ t <;> simp [hz,h,hb]
  | other he hb =>
    refine ⟨a,he.mono (fun z hz => ?_)⟩
    by_cases h : z ∈ t <;> simp [hz,h,hb]

structure Pairing (f : X → Y) (w : X → ℤ) (G : Set Y) (y : Y) where
  c : (x : f ⁻¹' {y}) → Branch f x.val
  weight : ∀ x, f x = y → ∀ᶠ u in 𝓝 x, w u = w x
  mate : Equiv.Perm (f ⁻¹' {y})
  sides : ∀ x, Matched G y (c x).side (c (mate x)).side (w x.val) (w (mate x).val)

theorem Pairing.constant [T2Space X] (c : Pairing f w G y) (hf : IsProperMap f) :
    ∃ U ∈ 𝓝 y, ∀ z ∈ U ∩ G, ∀ v ∈ U ∩ G, count f w z = count f w v := by
  classical
  let _ := (finite hf c.c).fintype
  choose a ha using fun x => (c.sides x).pair
  have h : ∀ᶠ z in 𝓝[G] y, count f w z + count f w z = ∑ x, a x := by
    filter_upwards [(counting hf c.c c.weight).filter_mono nhdsWithin_le_nhds,
      eventually_all.mpr ha] with z hz ha
    let u := fun x => if z ∈ (c.c x).side then w x.val else 0
    calc
      _ = (∑ x, u x) + ∑ x, u (c.mate x) := by rw [hz.2,Equiv.sum_comp]
      _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun x _ => ha x)
  refine ⟨_,eventually_nhdsWithin_iff.mp h,fun u hu v hv => ?_⟩
  have he := (hu.1 hu.2).trans (hv.1 hv.2).symm
  omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem zero_dense [T2Space X] {f : X → E} {C B : Set E} (hf : IsProperMap f)
    (hC : dimH C < Module.finrank ℝ E) (hB : dimH B < (Module.finrank ℝ E - 1 : ℕ))
    (hBC : B ⊆ C) (hpair : ∀ y ∉ B, Nonempty (Pairing f w Cᶜ y))
    {l : E →L[ℝ] ℝ} {v : E} (hv : l v = 1) {a : ℝ} (hlo : ∀ x, a ≤ l (f x)) :
    Dense {z | z ∉ C ∧ (f ⁻¹' {z}).Finite ∧ count f w z = 0} := by
  have hh (z : E) (hz : z ∉ B) := (hpair z hz).some.constant hf
  have hz (z : E) (_ : z ∉ C) (ht : l z < a) : count f w z = 0 := by
    have he : f ⁻¹' {z} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun x hx => ht.not_ge ((show f x = z from hx) ▸ hlo x))
    simp [count,he]
  apply (signed_zero (dense_compl_of_dimH_lt_finrank hC) hB hh hv a hz).mono
  intro x hx
  exact ⟨hx.1,finite hf (hpair x (fun h => hx.1 (hBC h))).some.c,hx.2⟩

end

end SharpLN.FiberDescent.Degree
