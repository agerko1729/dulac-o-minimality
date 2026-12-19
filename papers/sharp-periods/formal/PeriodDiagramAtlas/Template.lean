module

public import PeriodDiagramAtlas.Validity
public import PeriodDiagramAtlas.Scalars
public import PeriodDiagramAtlas.AtlasInput
public import PeriodIntrinsic.Syntax

@[expose] public section

/-!
# Cancellation by finite lists of equal composites

The formal identity on the arrows is equivalent
to partitioning their two-step composites into
lists of equal maps with vanishing total weight.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles.Chains
open scoped Classical

namespace SharpPeriods.Diagram

variable {ι X : Type} [Fintype ι] (f : ι → X) (w : ι → ℂ)

def Grouped : Prop := ∃ (n : ℕ) (g : ι → Fin n),
  (∀ i j, g i = g j → f i = f j) ∧ ∀ r, ∑ i ∈ Finset.univ.filter (fun i => g i = r), w i = 0

theorem grouping : ∑ i, w i • atom (f i) = 0 ↔ Grouped f w := by
  constructor
  · intro h
    let S := Finset.univ.image f
    let E := Fintype.equivFin S
    let g := fun i => E ⟨f i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    refine ⟨_,g,fun i j he => congrArg Subtype.val (E.injective he),fun r => ?_⟩
    let x := (E.symm r).val
    have he (i) : g i = r ↔ f i = x := by
      rw [← E.apply_symm_apply r]
      exact E.injective.eq_iff.trans Subtype.ext_iff
    have ht := congrArg (fun z : Free X => z x) h
    simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,atom,Finsupp.single_apply,smul_eq_mul,mul_ite,
      mul_one,mul_zero,Finsupp.zero_apply] at ht
    simpa only [Finset.sum_filter,he] using ht
  · rintro ⟨n,g,hg,hw⟩
    rw [← Finset.sum_fiberwise Finset.univ g]
    refine Finset.sum_eq_zero fun r _ => ?_
    let I := Finset.univ.filter (fun i => g i = r)
    by_cases hi : I.Nonempty
    · obtain ⟨i,hi⟩ := hi
      have he : ∑ j ∈ I, w j • atom (f j) = ∑ j ∈ I, w j • atom (f i) :=
        Finset.sum_congr rfl fun j hj => by rw [hg j i ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi).2.symm)]
      change ∑ j ∈ I, w j • atom (f j) = 0
      rw [he,← Finset.sum_smul,show ∑ j ∈ I, w j = 0 from hw r,zero_smul]
    · change ∑ j ∈ I, _ = 0
      rw [Finset.not_nonempty_iff_eq_empty.mp hi,Finset.sum_empty]

variable {G : Shape}

def Shape.coefficient (G : Shape) {i j : G.Node} (a : G.Two i j) :=
  G.weight i _ a.2.1 * G.weight _ j a.2.2

theorem System.grouped (D : System G) : D.Cancel ↔ ∀ i j,
    Grouped (D.run (i := i) (j := j)) G.coefficient := by
  simp only [← grouping,Fintype.sum_sigma,Fintype.sum_prod_type]
  rfl

theorem Grouped.rational {n : ℕ} (c : ι → ℚ) (g : ι → Fin n) (he : ∀ i, w i = (c i : ℂ))
    (hg : ∀ i j, g i = g j → f i = f j)
    (hr : ∀ r, ∑ i ∈ Finset.univ.filter (fun i => g i = r), c i = 0) : Grouped f w := by
  refine ⟨n,g,hg,fun r => ?_⟩
  simp only [he,← Rat.cast_sum,hr,Rat.cast_zero]

end SharpPeriods.Diagram

end

/-!
## Checking validity on the supplied arrows

A family of continuous maps with the displayed
graphs determines the chosen arrows uniquely.
Formal cancellation may be checked by grouping
the composites on the original loci.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram

def Shape.Rational (G : Shape) := ∀ i j e, ∃ w : ℚ, G.weight i j e = (w : ℂ)

namespace Charted.Scheme

variable {G : Shape} {a : ℕ} (A : Scheme G a) (t : RealSpace a)

abbrev Family := ∀ i j, G.Edge i j → C(↥(A.space t j),↥(A.space t i))

def Displayed (f : A.Family t) := ∀ i j e,
  Displays (A.space t j) (A.space t i) (A.edges t i j e) (f i j e)

def prescribed (f : A.Family t) : System G :=
  ⟨fun i => TopCat.of (A.space t i),f⟩

theorem Displayed.possible {f : A.Family t} (h : A.Displayed t f) : A.Possible t :=
  fun i j e => (h i j e).feasible

theorem Displayed.eq {f : A.Family t} (h : A.Displayed t f) (ht : A.Possible t) :
    A.system t ht = A.prescribed t f :=
  congrArg (A.prescribed t) (funext fun i => funext fun j => funext fun e => (ht i j e).displays.unique (h i j e))

theorem valid_grouped : t ∈ A.valid ↔ ∃ f : A.Family t, A.Displayed t f ∧
    ∀ i j, Grouped ((A.prescribed t f).run (i := i) (j := j)) G.coefficient := by
  rw [A.valid_iff]
  constructor
  · rintro ⟨ht,hc⟩
    exact ⟨fun i j e => (ht i j e).map,fun i j e => (ht i j e).displays,(A.system t ht).grouped.mp hc⟩
  · rintro ⟨f,hf,hc⟩
    refine ⟨hf.possible A t,?_⟩
    rw [hf.eq A t]
    exact (A.prescribed t f).grouped.mpr hc

end Charted.Scheme

namespace Charted.Forms

variable {G : Shape} {a k : ℕ} {B : Bundle G (RealSpace a)} {F : Coordinates B}
    {t : RealSpace a} {A : Forms F}

theorem Regular.cocycle_iff (h : A.Regular t k) : A.Cocycle t k ↔ A.ambient.Cocycle t k :=
  ⟨Cocycle.realizes,fun h' => ⟨h,fun n i hn g x hg he =>
    (h.compute hn g x hg he).trans (h'.closed n i hn g x hg he)⟩⟩

theorem Regular.cocycle (h : A.Regular t k) (hd : A.ambient.Differential t k) : A.Cocycle t k :=
  h.cocycle_iff.mpr hd.cocycle

end Charted.Forms

end SharpPeriods.Diagram

end

/-!
## Diagram templates

The tests for a node or a joint graph are charged
by the syntax of their polynomial and Boolean trees.
An arrow may instead be given on several domains
by local formulas with nonzero denominators.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles.Size SharpPeriods.Triangulating

namespace SharpPeriods.Diagram.Charted

variable {a b m n k N j r : ℕ}

inductive ArrowSyntax (N : ℕ) : Set (RealSpace (a+(m+n))) → Prop
  | graph {S} (h : TemplateBound S N) : ArrowSyntax N S
  | pieces (E : Pieces a m n) (h : E.count ≤ N)
      (hs : ∀ i, TemplateBound (E.source i) N)
      (hm : ∀ i, Intrinsic.MapDescription N (E.source i) (E.map i)) : ArrowSyntax N E.union

theorem ArrowSyntax.low {S : Set (RealSpace (a+(m+n)))} (h : ArrowSyntax (a := a) (m := m) (n := n) N S) :
    Low N 5 (· ∈ S) := by
  cases h with
  | graph ht => exact (SharpPeriods.Forms.signs_tree ht).mono (Counts.up (by decide : 2 ≤ 5))
  | pieces E h hs hm =>
    apply E.low ((Fits.start h).widen (by decide : 0 ≤ 3))
    · exact fun i => (SharpPeriods.Forms.signs_tree (hs i)).mono (Counts.up (by decide : 2 ≤ 3))
    · exact fun i => (hm i).describes

structure Sections.Syntax (S : Sections a) (N : ℕ) : Prop where
  degree : S.dimension ≤ N
  nodes : S.shape.count ≤ N
  edges : ∀ i j, S.shape.edges i j ≤ N
  size : ∀ i, S.scheme.dim i ≤ N
  loci : ∀ i, TemplateBound (S.scheme.locus i) N
  arrows : ∀ i j e, ArrowSyntax (a := a) (m := S.scheme.dim j) (n := S.scheme.dim i) N (S.scheme.arrow i j e)
  forms : ∀ n i, n+S.shape.level i = S.dimension → Intrinsic.Atlas.Syntax N (S.forms n i)

theorem Sections.Syntax.bounded {S : Sections a} (h : S.Syntax N) (ha : a ≤ N) : S.Bounded N 5 := by
  have hw : ∀ {u : ℕ}, u ≤ N → Fits N 5 u := fun hu => (Fits.start hu).widen (by decide)
  refine ⟨⟨⟨?_,hw ha,hw h.degree,hw h.nodes,fun i j => hw (h.edges i j)⟩,?_,fun i j e => (h.arrows i j e).low⟩,
    fun n i hn => (h.forms n i hn).bounded⟩
  · exact fun i => ((Fits.start ha).add (Fits.start (h.size i))).widen (by decide)
  · exact fun i => (SharpPeriods.Forms.signs_tree (h.loci i)).mono (Counts.up (by decide : 2 ≤ 5))

def Presented : DataClass := fun {_ a _ N _} Z =>
  ∃ S : Sections a, S.Syntax N ∧ Z.pairing = S.pairing ∧ ∀ y ∈ Z.domain, suffix y ∈ S.used

theorem Presented.given {Z : Branch b a m N r} (h : Presented Z) : Given 5 Z := by
  obtain ⟨S,hS,he,hu⟩ := h
  have := Z.dimension
  exact ⟨S,hS.bounded (by omega),he,hu⟩

end SharpPeriods.Diagram.Charted

end

/-!
## Direct analytic costs and definability

The map descriptions use five iterations for
syntax and forty-four for compatibility. The
test budget of the branch domain enters only
at the final assembly.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles.Size SharpPeriods.Triangulating SharpLN.Filtration

namespace SharpPeriods.Diagram.Charted

variable {b a m N j r p : ℕ} {Z : Branch b a m N r} {L : Assignment}

theorem Given.definable (h : Given j Z) (hL : Converse.Integrals L) : Converse.Def L Z.graph :=
  h.admits.definable hL

theorem Presented.definable (h : Presented Z) (hL : Converse.Integrals L) : Converse.Def L Z.graph :=
  h.given.definable hL

theorem included (hL : Converse.Integrals L) (K : ℕ → ℕ) : Converse.Included (Periods Presented K) L := by
  apply Converse.of_atoms
  intro n S F D hZ
  cases hZ with
  | graph Z he => exact he.definable hL

attribute [local irreducible] Counts.upper levelZero height

theorem Given.cost (h : Given j Z) (hp : IntegralBound (Counts.upper p)) :
    Z.Price (Counts.upper (j+373+p) N) := by
  rw [show j+373+p = j+44+329+p by omega]
  exact h.admits.cost hp

theorem Presented.cost (h : Presented Z) (hp : IntegralBound (Counts.upper p)) :
    Z.Price (Counts.upper (378+p) N) :=
  h.given.cost hp

theorem periods_of (h : IntegralBound (Counts.upper p)) {K : ℕ → ℕ} (hp : Primrec K) (hm : Monotone K)
    (hk : ∀ n, Counts.upper (378+p) n ≤ K n) : Conclusion Presented K := by
  refine conclusion hp hm (fun N => ?_) (fun _ _ _ N _ _ he => (he.cost h).widen (hk N))
  exact (by omega : N+1 ≤ 2^20+N) |>.trans ((Counts.initial _ N).trans (hk N))

end SharpPeriods.Diagram.Charted