module

public import PeriodCycles.Flags
public import PeriodCycles.Travel

@[expose] public section

/-!
# Deleting the excluded faces of a flag

The straight-line homotopy preserves the largest face.
If the boundary is relatively closed, the retraction
induces inverse isomorphisms in relative singular homology
with complex coefficients.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set unitInterval

namespace Transport

namespace Flags

variable {V : Type} [Fintype V] [PartialOrder V] {D E : Set V} {x y : Vector V}

def mix (t : I) (x y : Vector V) : Vector V := (1-(t:ℝ)) • x + (t:ℝ) • y

omit [Fintype V] [PartialOrder V] in
@[simp] theorem mix_zero (x y : Vector V) : mix 0 x y = x := by simp [mix]

omit [Fintype V] [PartialOrder V] in
@[simp] theorem mix_one (x y : Vector V) : mix 1 x y = y := by simp [mix]

omit [Fintype V] [PartialOrder V] in
@[simp] theorem mix_self (t : I) (x : Vector V) : mix t x x = x := by simp [mix,← add_smul]

omit [PartialOrder V] in
theorem mix_mem (t : I) (hx : x ∈ std V) (hy : y ∈ std V) : mix t x y ∈ std V := by
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (hx.1 i))
    (mul_nonneg t.2.1 (hy.1 i)),?_⟩
  simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    hx.2,hy.2,mul_one,sub_add_cancel]

omit [Fintype V] [PartialOrder V] in
theorem continuous_mix {T : Type} [TopologicalSpace T] {t : T → I} {f g : T → Vector V}
    (ht : Continuous t) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => mix (t z) (f z) (g z)) := by
  have h := continuous_subtype_val.comp ht
  exact ((continuous_const.sub h).smul hf).add (h.smul hg)

def deform (D : Set V) (t : I) (x : Vector V) := mix t x (retract D x)

theorem deform_fixed (hx : x ∈ core D) (t : I) : deform D t x = x := by
  rw [deform,retract_fixed hx,mix_self]

theorem deform_ne (hx : x ∈ inside D) (t : I) {i : V} (h : deform D t x i ≠ 0) : x i ≠ 0 := by
  intro he
  have hh := not_ne_iff.mp (fun hn => ((retract_ne hx i).mp hn).2 he)
  exact h (by simp [deform,mix,he,hh])

theorem deform_last (hx : x ∈ inside D) (t : I) {i : V} (hi : Last x i) :
    Last (deform D t x) i := by
  refine ⟨?_,fun j hj => hi.2 _ (deform_ne hx t hj)⟩
  have hh := retract_last hx hi
  by_cases ht : t = 0
  · simpa [deform,ht] using hi.1
  have hp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun he => ht (Subtype.ext he.symm))
  exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) (hx.1.1 i))
    (mul_pos hp (lt_of_le_of_ne ((retract_mem hx).1.1 i) hh.1.symm))).ne'

theorem deform_mem (hx : x ∈ inside D) (he : x ∈ inside E) (t : I) :
    deform D t x ∈ inside E := by
  obtain ⟨i,hi,hm⟩ := he.2.2
  exact ⟨mix_mem t hx.1 (retract_mem hx).1,
    fun j k hj hk => hx.2.1 _ _ (deform_ne hx t hj) (deform_ne hx t hk),i,hi,deform_last hx t hm⟩

def deformation (D : Set V) : C(I × ↥(inside D),↥(inside D)) :=
  ⟨fun z => ⟨deform D z.1 z.2.val,deform_mem z.2.property z.2.property z.1⟩,
    (continuous_mix continuous_fst (continuous_subtype_val.comp continuous_snd)
      ((retract_continuous D).domRestrict.comp continuous_snd)).subtype_mk _⟩

abbrev original (D E : Set V) := pair {x : inside D | x.val ∈ inside E}

abbrev finitePart (D E : Set V) := pair {x : core D | x.val ∈ core E}

def inclusion (D E : Set V) : finitePart D E ⟶ original D E :=
  ofMap ⟨fun x => ⟨x.val,core_subset _ x.property⟩,continuous_subtype_val.subtype_mk _⟩
    (fun _ h => core_subset _ h)

def retraction (h : Lower D E) : original D E ⟶ finitePart D E := by
  let f : C(↥(inside D),↥(core D)) :=
    ⟨fun x => ⟨retract D x.val,retract_mem x.property⟩,(retract_continuous D).domRestrict.subtype_mk _⟩
  refine ofMap f (fun x hx => core_inside h (retract_mem x.property) ?_)
  change retract D x.val ∈ inside E
  simpa [deform] using deform_mem x.property hx 1

theorem incl_retract (h : Lower D E) : inclusion D E ≫ retraction h = 𝟙 _ := by
  apply pair_ext
  ext x : 1
  exact Subtype.ext (retract_fixed x.property)

theorem retract_incl (h : Lower D E) (n : ℕ) :
    (singular n).map (retraction h ≫ inclusion D E) = 𝟙 _ := by
  rw [← (singular n).map_id]
  symm
  apply relative_homotopy n (deformation D) (fun t x hx => deform_mem x.property hx t)
  · intro x; exact Subtype.ext (mix_zero _ _)
  · intro x; exact Subtype.ext (mix_one _ _)

/-- No nonemptiness hypothesis on either part of the pair. -/
def retractIso (h : Lower D E) (n : ℕ) :
    (singular n).obj (finitePart D E) ≅ (singular n).obj (original D E) where
  hom := (singular n).map (inclusion D E)
  inv := (singular n).map (retraction h)
  hom_inv_id := by rw [← Functor.map_comp,incl_retract,(singular n).map_id]
  inv_hom_id := by rw [← Functor.map_comp,retract_incl]

end Flags

end Transport

end SharpPeriods.Cycles
