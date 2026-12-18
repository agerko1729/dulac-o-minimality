module
public import OrdersQuestion
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Projection and logical operations on finite-dimensional definable sets -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.Orders.Defined
set_option autoImplicit false

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ]
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S T : Set X}

theorem inter (h : Defined L S) (k : Defined L T) : Defined L (S ∩ T) := fun _ _ e =>
  (h _ e).inter (k _ e)
theorem union (h : Defined L S) (k : Defined L T) : Defined L (S ∪ T) := fun _ _ e =>
  (h _ e).union (k _ e)
theorem compl (h : Defined L S) : Defined L Sᶜ := fun _ _ e => (h _ e).compl
theorem diff (h : Defined L S) (k : Defined L T) : Defined L (S \ T) := h.inter k.compl
theorem univ : Defined L (Set.univ : Set X) := fun _ _ _ => definable_univ
theorem empty : Defined L (∅ : Set X) := fun _ _ _ => definable_empty

theorem pull (h : Defined L S) (f : Y →L[ℝ] X) : Defined L (f ⁻¹' S) :=
  fun _ _ e => h _ (f.toLinearMap.comp e)

theorem finite_iUnion {ι : Type} [Finite ι] {s : ι → Set X}
    (h : ∀ i, Defined L (s i)) : Defined L (⋃ i, s i) := by
  intro α _ e
  rw [preimage_iUnion]
  exact definable_iUnion_of_finite fun i => h i α e

theorem finite_iInter {ι : Type} [Finite ι] {s : ι → Set X}
    (h : ∀ i, Defined L (s i)) : Defined L (⋂ i, s i) := by
  intro α _ e
  rw [preimage_iInter]
  exact definable_iInter_of_finite fun i => h i α e

theorem imp {P Q : X → Prop} (h : Defined L {x | P x}) (k : Defined L {x | Q x}) :
    Defined L {x | P x → Q x} := by
  simp only [imp_iff_not_or]
  exact h.compl.union k

theorem not {P : X → Prop} (h : Defined L {x | P x}) : Defined L {x | ¬ P x} := h.compl

theorem given [FiniteDimensional ℝ X] (h : Defined L S) : FamilyQuestion.Given L S := by
  let n := Module.finrank ℝ X
  let e : (Fin n → ℝ) ≃L[ℝ] X := .ofFinrankEq (by simp [n])
  exact ⟨n,e ⁻¹' S,e.symm.toContinuousLinearMap,h (Fin n) e.toLinearEquiv.toLinearMap,
    Set.ext fun x => by simp⟩

variable [FiniteDimensional ℝ Y]

theorem ex {P : X × Y → Prop} (h : Defined L {w | P w}) : Defined L {x | ∃ y, P (x,y)} := by
  let n := Module.finrank ℝ Y
  let d : (Fin n → ℝ) ≃L[ℝ] Y := .ofFinrankEq (by simp [n])
  intro ι _ e
  let p : ((ι ⊕ Fin n) → ℝ) →ₗ[ℝ] X × Y :=
    { toFun := fun w => (e (w ∘ Sum.inl), d (w ∘ Sum.inr))
      map_add' := fun u v => Prod.ext (e.map_add (u ∘ Sum.inl) (v ∘ Sum.inl))
        (d.map_add (u ∘ Sum.inr) (v ∘ Sum.inr))
      map_smul' := fun c u => Prod.ext (e.map_smul c (u ∘ Sum.inl)) (d.map_smul c (u ∘ Sum.inr)) }
  have hp : (Set.univ : Set ℝ).Definable L {w : ι → ℝ | ∃ u, P (e w,d u)} :=
    (h _ p).exists_of_finite
  convert hp using 1
  ext v
  exact ⟨fun ⟨y,hy⟩ => ⟨d.symm y,by rwa [d.apply_symm_apply]⟩,fun ⟨u,hu⟩ => ⟨d u,hu⟩⟩

theorem every {P : X × Y → Prop} (h : Defined L {w | P w}) : Defined L {x | ∀ y, P (x,y)} := by
  simpa only [not_exists,not_not] using h.not.ex.not

end Speissegger.Orders.Defined
