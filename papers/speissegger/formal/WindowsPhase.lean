module
public import WindowsAnalytic
public import Speissegger.Subanalytic.Term.Single

/-!
# Removing a thin phase set

Term elimination applies to the extension of the family by zero. The
dense open family provided by the expression is then intersected with
the original domain.
-/

@[expose] public section
noncomputable section
open Set Filter Topology DulacOmin
namespace Speissegger.Windows
open Question FamilyQuestion

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {f : A × Plane → ℝ} {D : Set (A × Plane)}

theorem expression (h : Subanalytic.Terms.Expression f) : GenericAnalytic f := by
  induction h with
  | linear L => exact GenericAnalytic.linear L
  | const r => exact GenericAnalytic.const r
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | div _ _ hf hg => exact hf.div hg
  | power q _ hf => exact GenericAnalytic.power q hf
  | box _ hr hR ha hf => exact (GenericAnalytic.tuple hf).box hr hR ha

theorem phase (hf : Subanalytic.Respects (D.indicator f)) (hd : Definable sourceAtoms D)
    (ho : ∀ a, IsOpen (fibre D a)) :
    ∃ E ⊆ D, Definable sourceAtoms E ∧
      ∀ a, IsOpen (fibre E a) ∧ interior (fibre (D \ E) a) = ∅ ∧
        AnalyticOnNhd ℝ (fun z => f (a,z)) (fibre E a) := by
  obtain ⟨G,hg,h⟩ := (expression hf.expression).2
  refine ⟨D ∩ G,inter_subset_left,hd.inter hg,fun a => ⟨(ho a).inter (h a).1,?_,?_⟩⟩
  · have hs : fibre (D \ (D ∩ G)) a ⊆ (fibre G a)ᶜ :=
      fun _ hz hm => hz.2 ⟨hz.1,hm⟩
    exact subset_empty_iff.mp ((interior_mono hs).trans_eq (h a).2.1.interior_compl)
  · intro z hz
    exact ((h a).2.2 z hz.2).congr
      (((ho a).eventually_mem hz.1).mono fun y hy => indicator_of_mem (show (a,y) ∈ D from hy) f)

end Speissegger.Windows
