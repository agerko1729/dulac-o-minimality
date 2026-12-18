module

public import SharpLN.FirstOrder
public import SharpLN.ChosenExtension
public import SharpLN.RelativeGerms
public import SharpLN.FormatMinima
public import SharpLN.OriginalRegrading

/-!
# The named first-order graphs and their recursive integer charges

The public first-order language names the unrestricted exponential
and precisely the real graph restrictions of §6. The sharp rules
already grant the minimum recursively rounded charge, with either
convention for rounding a chain. They also grant these costs when
the continuation was supplied separately.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Filtration

open LN

noncomputable section

variable {n : ℕ} {A : Assignment} {B D : Cell n} {δ : ℝ} {f g : Space n → ℂ}

inductive RealGraphSymbol : (n : ℕ) → Set (RealSpace n) → Prop
  | ln {n : ℕ} {B : Cell n} {δ : ℝ} {f : Space n → ℂ} :
      LegalGraph B δ f → RealGraphSymbol (n+1) (graph B f)
  | exp : RealGraphSymbol 2 expGraph

theorem realGraphSymbol_iff (X : Set (RealSpace n)) :
    RealGraphSymbol n X ↔ ∃ F, Atoms 0 n X F 1 := by
  constructor
  · intro h
    cases h with
    | ln hg =>
      obtain ⟨_,h⟩ := legalGraph_iff.mp hg
      exact ⟨_,.ln h⟩
    | exp => exact ⟨2,.exp⟩
  · rintro ⟨F,hF⟩
    cases hF with
    | ln h => exact .ln (legalGraph_iff.mpr ⟨_,h⟩)
    | exp => exact .exp

theorem Rules.exhaustive_firstOrder (h : Rules A 0) (X : Set (RealSpace n)) :
    (∃ F D, A n X F D) ↔ (Set.univ : Set ℝ).Definable Model.language X :=
  (h.exhaustive X).trans (Model.definable_iff X).symm

theorem Rules.minimum_charge (h : Rules A 0) (hg : LegalGraph B δ f)
    (s : RecursiveFormat.Convention) :
    A (n+1) (graph B f) (max 2 (max (RecursiveFormat.charge s B δ f) (n+1))) 1 :=
  h.generators _ _ _ _ (.ln (RecursiveFormat.at_charge hg s))

theorem minimum_atMost (hg : LegalGraph B δ f) (s : RecursiveFormat.Convention) :
    OriginalCost.AtMost B δ f (RecursiveFormat.charge s B δ f) := by
  obtain ⟨t,ht,hk⟩ := OriginalCost.graph_of_budget (RecursiveFormat.at_charge hg s)
  exact fun _ he => ⟨t,ht,(Nat.ceil_le.mp hk).trans (le_add_of_nonneg_right he.le)⟩

theorem OriginalGraphs.minimum_charge (h : OriginalGraphs A) (hg : LegalGraph B δ f)
    (s : RecursiveFormat.Convention) :
    A (n+1) (graph B f) (max 2 (max (RecursiveFormat.charge s B δ f) (n+1))) 1 :=
  h _ _ _ _ _ (minimum_atMost hg s)

theorem Rules.chosen_extension (h : Rules A 0) (s : RecursiveFormat.Convention)
    (hp : 0 < δ) (hq : δ < 1) (hb : B.Agrees (D.extend δ⁻¹))
    (ho : (D.extend δ⁻¹).orderedOnExtension δ) (hr : D.real) (hc : ∃ c, D.budget c)
    (hg : Representable D g) (hv : ∀ x ∈ D.realDomain, (g (liftReal x)).im = 0)
    (hf : ∀ x ∈ B.realDomain, f (liftReal x) = g (liftReal x)) :
    A (n+1) (graph B f) (max 2 (max ⌈(RecursiveFormat.minimum s D g : ℝ) + 1/(1-δ)⌉₊ (n+1))) 1 := by
  have he := D.extend_inv hp.ne'
  have had := (Cell.admissibleExtension_iff hp hq.le).mpr ⟨ho,by rwa [he]⟩
  have hu : LegalGraph (D.extend δ⁻¹) δ g := ⟨hp,hq,had,by rwa [he],by rwa [he],by rwa [he]⟩
  rw [hb.graph_eq hf]
  simpa only [RecursiveFormat.charge,he] using h.minimum_charge hu s

theorem originalLegal_iff :
    LegalGraph B δ f ↔ ∃ t : ℝ, OriginalCost.Graph B δ f t :=
  legalGraph_iff.trans OriginalCost.graph_iff.symm

end

end SharpLN.Filtration
