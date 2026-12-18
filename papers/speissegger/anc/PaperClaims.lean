module
public import Speissegger.Statement
public import Speissegger.TwoConjectures

/-! Project the simultaneous theorem onto the formal parts of Theorems A-C.
All imports here lead only to statement files and Mathlib. -/

@[expose] public section
noncomputable section
open Set FirstOrder.Language
namespace Speissegger.Paper
open Question
open FamilyQuestion (Names Given)
set_option autoImplicit false

/-- One language and interpretation precede all inputs, degrees and gates. -/
def Claims : Prop :=
  ∃ (L : FirstOrder.Language.{0,0}) (i : L.Structure ℝ),
    letI := i
    Plain.RealExpansion L ∧ Plain.OMinimal L ∧
    -- A. The field is intrinsic. The default value is the ambient origin.
    (∀ X, AnalyticField X → ∀ W C, Sections W C → Names L (forwardGraph X W C)) ∧
    (∀ X, AnalyticField X → ∀ T G, Adapted X T G → ∀ w,
      let W := gates T w
      let C := interiors G
      ∃ F B : Space → Space, graph univ F = orientedGraph X W C ∧
        graph univ B = backwardGraph X W C ∧ Names L (graph univ F) ∧
        Names L (graph univ B) ∧
        ∀ ξ η b f, (coordinates F ξ η b f ∨ coordinates B ξ η b f) → Plain.Germ L f) ∧
    (∀ f, Correspondence f ∨ AlmostRegular f → Plain.Germ L f) ∧
    Plain.DulacGerms L ∧
    -- B. Include both joint graphs and existence on the maximal open interval.
    InitialValue.Families L ∧
    -- C. The exact distance test here requires a definable reference path.
    OrderQuestion.Families L ∧ SurfaceQuestion.Routes L ∧
    CycleQuestion.CoefficientFamilies L ∧ TransitionQuestion.Consequences L ∧
    LocalCycles.Families L ∧ LimitQuestion.PolynomialLimits L

/-- A named predicate gives ordinary Cartesian definability. -/
theorem in_coordinates {L : FirstOrder.Language} [L.Structure ℝ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (h : Names L S) {n : ℕ} (e : (Fin n → ℝ) →L[ℝ] E) :
    (univ : Set ℝ).Definable L (e ⁻¹' S) := by
  obtain ⟨R,hR⟩ := h n e
  apply Set.Definable.mono (B := univ) (A := ∅) _ (empty_subset _)
  refine empty_definable_iff.mpr ⟨R.formula Term.var, ?_⟩
  ext x
  simpa only [mem_preimage,mem_ofPred_eq,Formula.realize_rel,Term.realize_var] using (hR x).symm

private theorem short {L : FirstOrder.Language} [L.Structure ℝ]
    {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Names L (graph (Ioo 0 a) f)) :
    Plain.Germ L f := by
  let pr (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact ⟨a, ha, in_coordinates hf ((pr 0).prod (pr 1))⟩

/-- This implication uses neither a research library nor a proof of Statement. -/
theorem of_statement (h : Statement) : Claims := by
  obtain ⟨d,P,hcourse,hP,ho,_,hr,hm,hc,ht,_,hl,hi,hv⟩ := h
  let L := language (functions d) P
  have real : Plain.RealExpansion L :=
    ⟨fun c => ⟨.constant c, fun _ => rfl⟩, ⟨.add, fun _ => rfl⟩,
     ⟨.multiply, fun _ => rfl⟩, ⟨.negate, fun _ => rfl⟩, ⟨.less, fun _ => Iff.rfl⟩,
     ⟨.exponential, fun _ => rfl⟩, fun _ a b f h => ⟨.restricted a b f h, fun _ => rfl⟩⟩
  have gs (f : ℝ → ℝ) (hg : f ∈ germs) : Plain.Germ L f := by
    let g : germs := ⟨f,hg⟩
    obtain ⟨a,ha,ha'⟩ := exists_between (hcourse.1 g)
    apply short ha
    intro k e
    exact ⟨.named _ (hP k (.inr ⟨g,a,e,⟨ha,.inl ha'⟩,rfl⟩)), fun _ => Iff.rfl⟩
  have rep (f : ℝ → ℝ) (hh : represented d f) : Plain.Germ L f := by
    obtain ⟨r,hr',hrep⟩ := hh
    obtain ⟨a,ha,ha'⟩ := exists_between hr'
    apply short ha
    intro k e
    exact ⟨.named _ (hP k ((hrep a ha (.inl ha')).2 k e)), fun _ => Iff.rfl⟩
  refine ⟨L,inferInstance,real,ho,?_,?_,?_,?_,hi,hm,hr,hc,ht,hv,hl⟩
  · intro X hX W C hS k e
    exact ⟨.named _ (hP k (.inl (.inr ⟨X,W,C,e,hX,hS,rfl⟩))), fun _ => Iff.rfl⟩
  · intro X hX T G ha w
    obtain ⟨F,B,he,hb,hFB,hfg⟩ := (hcourse.2.2.2 X hX).2 T G ha w
    exact ⟨F,B,he,hb,
      fun k e => ⟨.named _ (hP k (hFB k e).1), fun _ => Iff.rfl⟩,
      fun k e => ⟨.named _ (hP k (hFB k e).2), fun _ => Iff.rfl⟩,
      fun ξ η b f h => rep f (hfg ξ η b f h)⟩
  · intro f h
    exact h.elim (fun hg => gs f (.inl hg)) (fun hg => rep f (hcourse.2.2.1 f hg))
  · intro f G a Q c C h₀ hs ht' hc' hp hC Ω hg hreal he
    let s : DulacSeries := ⟨a,h₀,hs,ht',Q,c,hc',hp⟩
    exact gs f (.inr ⟨C,G,s,hC,hg,hreal,he⟩)

end Speissegger.Paper
