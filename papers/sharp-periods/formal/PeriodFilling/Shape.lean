module

public import PeriodFilling.Regular

@[expose] public section

/-!
# The inverse parametrization of a triangulated simplex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

namespace Atlas

variable {N : Budget} {p n : ℕ} (A : Atlas N p (coordinates n)) (h : A.Respects univ)

def sectionMap : Simp A.K n := by
  choose f hf using fun x => h.covered (mem_univ x)
  have he : A.map ∘ f = id := funext hf
  exact ⟨f,A.embedding.continuous_iff.mpr (he.symm ▸ continuous_id)⟩

theorem section_eq (x : Delta n) : A.map (A.sectionMap h x) = x :=
  (h.covered (mem_univ x)).choose_spec

theorem section_inv (x : A.K) : A.sectionMap h (A.map x) = x :=
  A.embedding.injective (A.section_eq h (A.map x))

def shape : Simp (Vector A.α) n := (incl A.K).comp (A.sectionMap h)

theorem shape_inj : Function.Injective (A.shape h) := by
  intro x y he
  have he' : A.sectionMap h x = A.sectionMap h y := Subtype.ext he
  exact (A.section_eq h _).symm.trans ((congrArg A.map he').trans (A.section_eq h _))

theorem shape_range : range (A.shape h) ⊆ A.K :=
  fun _ ⟨x,hx⟩ => hx ▸ (A.sectionMap h x).property

theorem shape_label {S : Set (Delta n)} (hs : A.Respects S) : Downward (A.shape h '' S) := by
  rintro _ ⟨x,hx,rfl⟩ y hy hh
  let z : A.K := ⟨y,A.lower _ (A.sectionMap h x).property y hy hh⟩
  refine ⟨A.map z,hs.lower (A.sectionMap h x) z ?_ hh,?_⟩
  · rwa [section_eq]
  exact congrArg Subtype.val (A.section_inv h z)

theorem anchored : Anchor N p (A.shape h) := by
  refine ⟨A.graph,A.test,fun x y => ?_⟩
  change A.graph (A.sectionMap h x).val y ↔ _
  rw [A.value,section_eq]

theorem adapted (hz : ∀ i, A.Respects (zeroFace i)) : Adapted (A.shape h) := by
  refine ⟨A.shape_inj h,(A.shape_range h).trans A.std,?_,fun i => A.shape_label h (hz i)⟩
  rw [← image_univ]
  exact A.shape_label h h

theorem replace_in {S : Set (Delta n)} (hs : A.Respects S) (hz : ∀ i, A.Respects (zeroFace i))
    {τ : Simp (Delta n) n} (hτ : τ ∈ (replace n (A.shape h)).support) (hc : τ (Chains.center n) ∈ S) :
    τ ∈ within S n := by
  have hh := (replace_spec (A.adapted h hz)).2
  have hg := own_hull (reflect_mapping (A.shape_inj h) hh hτ)
  intro x
  have ht := hs.lower (A.sectionMap h (τ (Chains.center n))) (A.sectionMap h (τ x))
    ((A.section_eq h _).symm ▸ hc) (hg.2 x).2
  rwa [section_eq] at ht

end Atlas
end SharpPeriods.Filling
