module
public import StrataFinite
public import OrdersSource
public import Speissegger.Answer.PlaneChart
public import Speissegger.COne.Enumeration

/-! # Finiteness and definability in the language of a single field -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Strata
open Question Orders
set_option autoImplicit false

open FirstOrder.Language FirstOrder.Language.Structure
open Hilbert16.Interior.Bridge DulacOmin

variable {V : Plane → Plane} {X : Space → Space}

theorem tame {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Orders.Field L]
    (hL : Interprets sourceAtoms L) : Tame L := by
  constructor
  · intro S hs
    let q := ContinuousLinearMap.snd ℝ ℝ ℝ
    exact (Speissegger.COne.finite_rim source_tests ((hs.pull q).source hL) 0).union
      (Speissegger.COne.finite_rim source_tests ((hs.compl.pull q).source hL) 0)
  · intro S hs hf
    obtain ⟨n,hn⟩ := Speissegger.COne.finite_bound source_tests (hs.source hL) hf
    refine ⟨n,fun x => ?_⟩
    exact_mod_cast (ncard_le_encard (FamilyQuestion.fibre S x)).trans (hn x)
  intro f hf
  let p := Orders.Map.var (L := L) (X := Plane)
  exact Speissegger.COne.diffSet_cofinite source_tests ((p.snd.map hf).source hL) 0

theorem velocity_map (V : Plane → Plane) : Orders.Map (Strata.over V) V := by
  let n := Module.finrank ℝ (Plane × Plane)
  let e : (Fin n → ℝ) ≃L[ℝ] (Plane × Plane) := .ofFinrankEq (by simp [n])
  let S := e ⁻¹' Question.graph univ V
  have h : (univ : Set ℝ).Definable (Strata.over V) S := by
    let R : (Strata.over V).Relations n := Question.Predicate.named S ⟨e.toContinuousLinearMap,rfl⟩
    apply Set.Definable.mono (B := univ) (A := ∅) _ (empty_subset _)
    refine empty_definable_iff.mpr ⟨R.formula Term.var,?_⟩
    ext v
    simp only [mem_ofPred_eq,Formula.realize_rel,Term.realize_var]
    rfl
  exact Orders.of_given ⟨n,S,e.symm.toContinuousLinearMap,h,Set.ext fun x => by simp [S]⟩

theorem velocity_allowed (hX : AnalyticField X) (k : ℕ) :
    velocityPred (planeField X) k ⊆ fields k := by
  rintro _ ⟨e,rfl⟩
  exact plane_field_allowed X hX k e

theorem intrinsic_tame (hX : AnalyticField X) : Tame (Strata.over (planeField X)) :=
  tame (Orders.interpretation (fun k S h => fields_definable k S (velocity_allowed hX k h)))

private def op : {k : ℕ} → Op k → inputLanguage.Functions k
  | _,.add => Question.Operation.add
  | _,.mul => Question.Operation.multiply

private def rel (hX : AnalyticField X) : {k : ℕ} → (Strata.over (planeField X)).Relations k →
    inputLanguage.Relations k
  | _,.less => Question.Predicate.less
  | k,.named S h => Question.Predicate.named S (velocity_allowed hX k h)

private def embed (hX : AnalyticField X) : Strata.over (planeField X) →ᴸ inputLanguage where
  onFunction := @op
  onRelation := @rel X hX

private instance (hX : AnalyticField X) : (embed hX).IsExpansionOn ℝ where
  map_onFunction f _ := by cases f <;> rfl
  map_onRelation r _ := by cases r <;> rfl

theorem described (hX : AnalyticField X) {H : Set Plane} (hh : Orders.Defined (Strata.over (planeField X)) H) :
    Described H := by
  let n := Module.finrank ℝ Plane
  let e : (Fin n → ℝ) ≃L[ℝ] Plane := .ofFinrankEq (by simp [n])
  have hd := hh (Fin n) e.toLinearEquiv.toLinearMap
  exact ⟨n,e ⁻¹' H,e.toContinuousLinearMap,hd.map_expansion (embed hX),(e.surjective.image_preimage H).symm⟩

end Speissegger.Strata
