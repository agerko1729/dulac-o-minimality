module
public import OrdersScalar
public import OrdersDefined

/-! # Definable maps on finite-dimensional real spaces -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.Orders
set_option autoImplicit false

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ]
  {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem of_given [Field L] {S : Set X} (hs : FamilyQuestion.Given L S) : Defined L S := by
  obtain ⟨n,T,p,h,rfl⟩ := hs
  intro ι _ e
  exact h.preimage_map (linearTuple (p.toLinearMap.comp e))

theorem Defined.singleton [Field L] [FiniteDimensional ℝ X] (a : X) : Defined L {a} := by
  let n := Module.finrank ℝ X
  let d : X ≃L[ℝ] (Fin n → ℝ) := .ofFinrankEq (by simp [n])
  intro ι _ e
  have he : e ⁻¹' {a} = ⋂ i, {v | d (e v) i = d a i} := by
    ext v
    simp only [mem_preimage,mem_singleton_iff,mem_iInter,mem_ofPred_eq,← funext_iff,d.injective.eq_iff]
  rw [he]
  exact definable_iInter_of_finite fun i =>
    (linearTuple (L := L) (d.toLinearEquiv.toLinearMap.comp e) i).ofPred_eq_const (mem_univ _)

theorem Defined.origin [Field L] [FiniteDimensional ℝ X] : Defined L ({0} : Set X) :=
  .singleton 0

namespace Map
variable {f : X → Y}

theorem graph (hf : Map L f) : Defined L (Question.graph univ f) := hf
theorem relation (hf : Map L f) : Defined L {z : X × Y | f z.1 = z.2} := by
  simpa only [Orders.Map,Question.graph,mem_univ,true_and] using hf

theorem of_relation (hf : Defined L {z : X × Y | f z.1 = z.2}) : Map L f := by
  simpa only [Orders.Map,Question.graph,mem_univ,true_and] using hf

theorem linear [Field L] [FiniteDimensional ℝ Y] (p : X →L[ℝ] Y) : Map L p := by
  apply of_relation
  let q := p.comp (ContinuousLinearMap.fst ℝ X Y) - ContinuousLinearMap.snd ℝ X Y
  have he : {z : X × Y | p z.1 = z.2} = q ⁻¹' {0} :=
    Set.ext fun z => (sub_eq_zero (a := p z.1) (b := z.2)).symm
  rw [he]
  exact Defined.origin.pull q

theorem var [Field L] [FiniteDimensional ℝ X] : Map L (fun x : X => x) :=
  linear (ContinuousLinearMap.id ℝ X)

theorem const [Field L] [FiniteDimensional ℝ Y] (a : Y) : Map L (fun _ : X => a) := by
  apply of_relation
  have h : Defined L {w : X × Y | w.2 = a} := (Defined.singleton a).pull (ContinuousLinearMap.snd ℝ X Y)
  exact (show {w : X × Y | w.2 = a} = {w | a = w.2} from Set.ext fun _ => eq_comm) ▸ h

theorem pair {g : X → Z} (hf : Map L f) (hg : Map L g) : Map L (fun x => (f x,g x)) := by
  let p := ContinuousLinearMap.fst ℝ X (Y × Z)
  let q := ContinuousLinearMap.snd ℝ X (Y × Z)
  have h : Defined L {w : X × Y × Z | f w.1 = w.2.1 ∧ g w.1 = w.2.2} :=
    (hf.relation.pull (p.prod ((ContinuousLinearMap.fst ℝ Y Z).comp q))).inter
    (hg.relation.pull (p.prod ((ContinuousLinearMap.snd ℝ Y Z).comp q)))
  apply of_relation
  simpa only [Prod.ext_iff] using h

theorem test [FiniteDimensional ℝ Y] {S : Set Y} (hf : Map L f) (hs : Defined L S) :
    Defined L {x | f x ∈ S} := by
  have h : Defined L {w : X × Y | f w.1 = w.2 ∧ w.2 ∈ S} :=
    hf.relation.inter (hs.pull (ContinuousLinearMap.snd ℝ X Y))
  simpa using h.ex

theorem map [FiniteDimensional ℝ Y] {g : Y → Z} (hf : Map L f) (hg : Map L g) :
    Map L (fun x => g (f x)) := by
  let p := ContinuousLinearMap.fst ℝ (X × Z) Y
  let q := ContinuousLinearMap.snd ℝ (X × Z) Y
  have h : Defined L {w : (X × Z) × Y | f w.1.1 = w.2 ∧ g w.2 = w.1.2} :=
    (hf.relation.pull (((ContinuousLinearMap.fst ℝ X Z).comp p).prod q)).inter
      (hg.relation.pull (q.prod ((ContinuousLinearMap.snd ℝ X Z).comp p)))
  apply of_relation
  simpa using h.ex

theorem apply [Field L] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]
    (hf : Map L f) (p : Y →L[ℝ] Z) : Map L (fun x => p (f x)) := hf.map (linear p)

variable [Field L] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]

theorem fst {g : X → Y × Z} (hg : Map L g) : Map L (fun x => (g x).1) :=
  hg.apply (ContinuousLinearMap.fst ℝ Y Z)

theorem snd {g : X → Y × Z} (hg : Map L g) : Map L (fun x => (g x).2) :=
  hg.apply (ContinuousLinearMap.snd ℝ Y Z)

theorem add {g : X → Y} (hf : Map L f) (hg : Map L g) : Map L (fun x => f x + g x) :=
  (hf.pair hg).apply (ContinuousLinearMap.fst ℝ Y Y + ContinuousLinearMap.snd ℝ Y Y)

theorem sub {g : X → Y} (hf : Map L f) (hg : Map L g) : Map L (fun x => f x - g x) :=
  (hf.pair hg).apply (ContinuousLinearMap.fst ℝ Y Y - ContinuousLinearMap.snd ℝ Y Y)

theorem eq {g : X → Y} (hf : Map L f) (hg : Map L g) : Defined L {x | f x = g x} := by
  simpa only [mem_singleton_iff,sub_eq_zero] using (hf.sub hg).test .origin

end Map

theorem Defined.image [Field L] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {S : Set X} (h : Defined L S) (p : X →L[ℝ] Y) : Defined L (p '' S) := by
  let t := Map.var (X := Y × X) (L := L)
  have hs : Defined L {w : Y × X | w.2 ∈ S ∧ p w.2 = w.1} :=
    (t.snd.test h).inter ((t.snd.apply p).eq t.fst)
  exact hs.ex

end Speissegger.Orders
