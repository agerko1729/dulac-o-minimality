module

public import PeriodIntrinsic.Syntax
public import PeriodIntrinsic.Theorem

@[expose] public section

/-!
# The stated size and degree bounds for chartwise period branches
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Counts SharpLN.Filtration

variable {a b m N r : ℕ} {X : Type} [TopologicalSpace X]

structure Sections.Syntax (A : Sections a X) (N : ℕ) : Prop where
  arity : A.ambient ≤ N
  degree : A.dimension ≤ N
  locus : TemplateBound (A.frame.incidence A.bundle.locus) N
  boundary : TemplateBound (A.frame.incidence A.bundle.boundary) N
  top : Atlas.Syntax N A.top
  lower : A.dimension ≠ 0 → Atlas.Syntax N A.lower

theorem Sections.Syntax.bounded {A : Sections a X} (h : A.Syntax N) (ha : a ≤ N) : A.Bounded N 5 :=
  ⟨((Size.Fits.start ha).add (Size.Fits.start h.arity)).widen (by decide),
    (Size.Fits.start h.degree).widen (by decide),
    (Forms.signs_tree h.locus).mono (up (by decide : 2 ≤ 5)),
    (Forms.signs_tree h.boundary).mono (up (by decide : 2 ≤ 5)),
    h.top.bounded,fun hn => (h.lower hn).bounded⟩

def Presented : DataClass := fun {_ a _ N _} Z =>
  ∃ A : Sections a Z.Space, A.Syntax N ∧ Z.pairing = A.pairing ∧ ∀ y ∈ Z.domain, suffix y ∈ A.used

theorem Presented.given {Z : Branch b a m N r} (h : Presented Z) : Given 5 Z := by
  obtain ⟨A,hA,he,hU⟩ := h
  have hb := Z.dimension
  exact ⟨A,hA.bounded (by omega),he,hU⟩

attribute [local irreducible] upper periodFormat

theorem presented {K : ℕ → ℕ} (hp : Primrec K) (hm : Monotone K)
    (hk : ∀ n, upper 542 n ≤ K n) : Conclusion Presented K := by
  exact conclusion hp hm (periods (j := 5) hp hm hk).2.2.1
    (fun _ _ _ N _ _ h => Elementary.price_enlarge h.given.price (hk N))

def InputClaims : Prop :=
  Conclusion Presented periodFormat ∧ Conclusion Presented (upper 542) ∧
    ∀ L, Converse.Integrals L → ∀ a b m N r (Z : Branch b a m N r), Presented Z → Converse.Def L Z.graph

theorem input_verified : InputClaims :=
  ⟨presented periodFormat_primrec periodFormat_mono (fun n => Counts.budget (by omega : 542 ≤ 2^20+n)),
    presented (upper_pr _) (upper_mono _) (fun _ => le_rfl),fun _ hL _ _ _ _ _ _ h => h.given.definable hL⟩

end SharpPeriods.Intrinsic
