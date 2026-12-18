module
public import Orders

/-! # Definability of fibrewise interior and closure -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Orders
open FamilyQuestion (fibre)
set_option autoImplicit false

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Field L]
  {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set (A × E)}

theorem Defined.fibre (hs : Defined L S) (a : A) : Defined L (FamilyQuestion.fibre S a) :=
  ((Map.const a).pair Map.var).test hs

omit [FiniteDimensional ℝ E] in
private theorem frame {n : ℕ} (d : E ≃L[ℝ] (Fin n → ℝ)) {s : Set E} {x : E} :
    x ∈ closure s ↔ ∀ r > (0:ℝ), ∃ y ∈ s, ∀ i, |d x i - d y i| < r := by
  have he : x ∈ closure s ↔ d x ∈ closure (d '' s) := by
    have eq : d '' closure s = closure (d '' s) := d.toHomeomorph.image_closure s
    rw [← eq]
    exact d.injective.mem_set_image.symm
  rw [he,Metric.mem_closure_iff]
  constructor
  · intro h r hr
    obtain ⟨_,⟨y,hy,rfl⟩,hu⟩ := h r hr
    exact ⟨y,hy,fun i => by simpa only [Real.dist_eq] using (dist_pi_lt_iff hr).mp hu i⟩
  intro h r hr
  obtain ⟨y,hy,hu⟩ := h r hr
  exact ⟨d y,mem_image_of_mem _ hy,(dist_pi_lt_iff hr).mpr (fun i => by simpa only [Real.dist_eq] using hu i)⟩

omit [FiniteDimensional ℝ A] in
theorem Map.abs_lt {f g : A → ℝ} (hf : Map L f) (hg : Map L g) :
    Defined L {x | |f x| < g x} := by
  simp only [_root_.abs_lt]
  exact (hg.neg.lt hf).inter (hf.lt hg)

theorem Defined.slice_closure (hs : Defined L S) :
    Defined L {w : A × E | w.2 ∈ closure (FamilyQuestion.fibre S w.1)} := by
  let n := Module.finrank ℝ E
  let d : E ≃L[ℝ] (Fin n → ℝ) := .ofFinrankEq (by simp [n])
  let t := Map.var (L := L) (X := ((A × E) × ℝ) × E)
  have hi : Defined L {w : ((A × E) × ℝ) × E | ∀ i, |d w.1.1.2 i - d w.2 i| < w.1.2} := by
    rw [ofPred_forall]
    refine .finite_iInter (fun i => ?_)
    let p := (ContinuousLinearMap.proj i).comp d.toContinuousLinearMap
    exact ((t.fst.fst.snd.apply p).sub (t.snd.apply p)).abs_lt t.fst.snd
  have h := (((t.fst.fst.fst.pair t.snd).test hs).inter hi).ex
  simp only [frame d]
  exact ((Defined.positive.pull (ContinuousLinearMap.snd ℝ (A × E) ℝ)).imp h).every

theorem Defined.slice_interior (hs : Defined L S) :
    Defined L {w : A × E | w.2 ∈ interior (FamilyQuestion.fibre S w.1)} := by
  have he : {w : A × E | w.2 ∈ interior (FamilyQuestion.fibre S w.1)} =
      {w | w.2 ∈ closure (FamilyQuestion.fibre Sᶜ w.1)}ᶜ := by
    ext ⟨a,x⟩
    change x ∈ interior (FamilyQuestion.fibre S a) ↔ x ∉ closure (FamilyQuestion.fibre S a)ᶜ
    simp only [closure_compl,mem_compl_iff,not_not]
  rw [he]
  exact hs.compl.slice_closure.compl

theorem Defined.local_test (hs : Defined L S) {f : A → E} (hf : Map L f) :
    Defined L {a : A | ∀ᶠ x in 𝓝 (f a), (a,x) ∈ S} := by
  have h := (Map.var.pair hf).test hs.slice_interior
  change Defined L {a : A | f a ∈ interior (FamilyQuestion.fibre S a)} at h
  simp only [mem_interior_iff_mem_nhds] at h
  exact h

theorem Defined.closure {U : Set E} (hu : Defined L U) : Defined L (_root_.closure U) :=
  (hu.pull (ContinuousLinearMap.snd ℝ ℝ E)).slice_closure.fibre 0

theorem Defined.interior {U : Set E} (hu : Defined L U) : Defined L (_root_.interior U) :=
  (hu.pull (ContinuousLinearMap.snd ℝ ℝ E)).slice_interior.fibre 0

end Speissegger.Orders
