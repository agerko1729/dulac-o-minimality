module

public import PeriodDiagramAtlas.Scalars
public import PeriodDiagramAtlas.Validity

@[expose] public section

/-!
# Restricting comparison to the slots actually used

The condition of agreeing with the prescribed forms
is imposed only on the parameter relation. No test
for this condition is added to the slot subdivision.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles.Size SharpPeriods.Triangulating
open SharpLN.Delineation

namespace SharpPeriods.Diagram.Charted

variable {b a m N j r d : ℕ} {Z : Branch b a m N r}

structure Input (L : Pairing a) (N j : ℕ) where
  base : Geometry L.bundle L.dimension (height N j)
  forms : Forms base.coords
  bounded : forms.Bounded L.dimension N j

def Input.Computes {L : Pairing a} (T : Input L N j) (t : RealSpace a) :=
  t ∈ T.base.valid ∧ T.forms.Regular t L.dimension ∧ T.forms.ambient.Evaluates t L.dimension (L.value t)

def Admits (j : ℕ) : DataClass := fun {_ _ _ N _} Z =>
  ∃ T : Input Z.pairing N j, ∀ y ∈ Z.domain, T.Computes (suffix y)

def Localized (Z : Branch b a m N r) (d : ℕ) := ∃ s : Finset (RPoly a), ListBound s d ∧
  ∀ y ∈ Z.domain, ∃ (V : Set (RealSpace a)) (q : ℕ) (g : Fin q → RealSpace a → ℂ) (w : Fin q → ℂ),
    Intrinsic.Scalars V g d ∧ ∀ z, JoinedIn (branchPiece Z.domain Z.label s y) y z →
      suffix z ∈ V ∧ Z.scalar z = ∑ i, w i * g i (suffix z)

theorem stage (N j k : ℕ) : Fits N (j+1+k) (height (height N j) k) := by
  rw [← Geometry.upper_eq_height k]
  exact Elementary.upper_at (fits_height N j) k

attribute [local irreducible] Counts.upper levelZero height

theorem Admits.localized (hZ : Admits j Z) : Localized Z (Counts.upper (j+289) N) := by
  obtain ⟨T,hv⟩ := hZ
  let M := height N j
  have hh := hierarchy M (by decide : 240 ≤ 242)
  have hd := (room T.base.small.degree).widen hh
  obtain ⟨s,hs,hS⟩ := T.base.cover.widen hh
  obtain ⟨hN,hq,he,hj⟩ := term_bounds T.base.small.degree T.base.small.nodes hd
  have hw : Fits N (j+247) (termCost (height M 242) M) :=
    (term_bound M).trans (stage N j 246)
  have ha : Fits N (j+247) M := hierarchy _ (by omega)
  have hc : Fits N (j+247) (height M 242) := (hq.trans he).trans hw
  have hcost : height M 242 ≤ Counts.upper (j+289) N := by
    rw [Geometry.upper_eq_height]
    exact hc.widen (by omega)
  refine ⟨s,hs.mono hcost,fun y hy => ?_⟩
  obtain ⟨U,hU,hx,⟨S⟩⟩ := hS _ (hv y hy).1
  have hy' : suffix y ∈ U := hx _ (fun _ _ => Iff.rfl)
  obtain ⟨c,hc⟩ := Z.continued y hy
  obtain ⟨E,hE⟩ := compare S T.base.small hd (T.base.maps.restrict hU hN) ⟨suffix y,hy'⟩ c
    (T.base.spans _ (hv y hy).1)
  let V := {t ∈ U | T.Computes t}
  have hG := E.scalars (V := V) T.forms (T.base.small.slots.trans ha) (T.base.small.degree.trans ha)
    (fun i => (Nat.le_add_left _ _).trans ((T.base.small.size i).trans ha))
    (he.trans hw) (hj.trans hw) (T.bounded.widen (by omega : j ≤ j+247))
    (fun _ ht => ht.1) (fun _ ht => ht.2.2.1)
  refine ⟨V,_,E.component T.forms,E.coefficient,hG,?_⟩
  rintro z ⟨γ,hγ⟩
  obtain ⟨w,ht,heq⟩ := hc z γ (fun i => ⟨(hγ i).1,(hγ i).2.1⟩)
  have hp : ∀ i, suffix (γ i) ∈ U := fun i => hx _ (fun p hm => ((hγ i).2.2 p hm).1)
  have hz : suffix z ∈ U := by simpa using hp 1
  have hf := hv z (by simpa using (hγ 1).1)
  have hk := Bundle.Travels.project Z.pairing.bundle (γ.map continuous_suffix) Z.pairing.dimension S.joint hy' hz hp ht
  have hu := hE T.forms.ambient ⟨suffix z,hz⟩ w hk _ hf.2.2
  exact ⟨⟨hz,hf⟩,heq.symm.trans (hu.trans (E.sum T.forms _).symm)⟩

end SharpPeriods.Diagram.Charted

end

/-!
## Analytic graph bounds and the integral language

The same scalar integral descriptions give both
the quantitative bound in the analytic filtration
and inclusion of the diagram reduct.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles.Size SharpPeriods.Triangulating SharpLN.Filtration

namespace SharpPeriods.Diagram.Charted

variable {b a m N j r d : ℕ} {Z : Branch b a m N r} {L : Assignment}

theorem Localized.cost (h : Localized Z d) (hd : N ≤ d) {P : ℕ → ℕ} (hp : IntegralBound P) :
    Z.Price (Cycles.chainCost P d) := by
  obtain ⟨s,hs,h⟩ := h
  have hq := Cycles.chainCost_large P d
  apply Z.price (by omega) (hs.mono (by omega))
  intro y hy
  obtain ⟨V,_,g,w,hg,he⟩ := h y hy
  obtain ⟨S,hS,hv⟩ := hg.price Z.coordinates (Z.dimension.trans hd) hp w Z.out
  refine ⟨S,hS,fun z hz v => ?_⟩
  obtain ⟨ht,hw⟩ := he z hz
  change v = (fun i => Z.out i (Z.scalar z)) ↔ _
  rw [hw]
  exact (hv _ ht _).symm

theorem Localized.definable (h : Localized Z d) (hL : Converse.Integrals L) : Converse.Def L Z.graph := by
  obtain ⟨s,_,h⟩ := h
  apply Converse.assemble (p := s) (Nat.le_add_right _ _) Z.coordinates Z.cuts
  intro y hy
  obtain ⟨V,_,g,w,hg,he⟩ := h y hy
  obtain ⟨S,hS,hv⟩ := hg.definable hL w Z.out
  refine ⟨S,hS,fun z hz v => ?_⟩
  obtain ⟨ht,hw⟩ := he z hz
  change _ ↔ v = (fun i => Z.out i (Z.scalar z))
  rw [hw]
  exact hv _ ht _

theorem Admits.definable (h : Admits j Z) (hL : Converse.Integrals L) : Converse.Def L Z.graph :=
  h.localized.definable hL

attribute [local irreducible] Counts.upper levelZero height

theorem Admits.cost (h : Admits j Z) {p : ℕ} (hp : IntegralBound (Counts.upper p)) :
    Z.Price (Counts.upper (j+329+p) N) := by
  have he := h.localized.cost (Counts.ascend _ _) hp
  have hb := Elementary.chain_within p
    (show Fits N (j+289) (Counts.upper (j+289) N) from (Geometry.upper_eq_height ..).le)
  refine he.widen ?_
  rw [Geometry.upper_eq_height (j+329+p),show j+329+p = j+289+p+40 by omega]
  exact hb

end SharpPeriods.Diagram.Charted

end

/-!
## Arrow formulas on finitely many charts

Each piece contributes a source condition and
a graph test. Compatibility on overlaps is
checked by feasibility of their union.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles.Size SharpPeriods.Triangulating

namespace SharpPeriods.Diagram.Charted

variable {a m n N j : ℕ}

structure Pieces (a m n : ℕ) where
  count : ℕ
  source : Fin count → Set (RealSpace (a+m))
  map : Fin count → RealSpace (a+m) → RealSpace n

namespace Pieces

variable (E : Pieces a m n)

def union : Set (RealSpace (a+(m+n))) :=
  {z | ∃ i, Fin.append (initial z) (initial (suffix z)) ∈ E.source i ∧
    suffix (suffix z) = E.map i (Fin.append (initial z) (initial (suffix z)))}

theorem reads (t : RealSpace a) (x : RealSpace m) (y : RealSpace n) :
    Fin.append t (Fin.append x y) ∈ E.union ↔
    ∃ i, Fin.append t x ∈ E.source i ∧ y = E.map i (Fin.append t x) := by
  simp only [union,mem_ofPred_eq,initial_append,suffix_append]

theorem low (hc : Fits N j E.count) (hs : ∀ i, Low N j (· ∈ E.source i))
    (hg : ∀ i, ∃ S : Set (RealSpace (a+m+n)), Low N j (· ∈ S) ∧ ∀ x ∈ E.source i, ∀ y, Fin.append x y ∈ S ↔ y = E.map i x) :
    Low N (j+2) (· ∈ E.union) := by
  have hq := (Copy.left a (m+n)).append ((Copy.left m n).comp (Copy.right a (m+n)))
  have hy := (Copy.right m n).comp (Copy.right a (m+n))
  have he : Fits N (j+1) (Fintype.card (Fin E.count)) := by rw [Fintype.card_fin]; exact hc.widen (by omega)
  refine Low.any he fun i => ?_
  obtain ⟨S,hS,hw⟩ := hg i
  exact (((hs i).copy hq).both (hS.copy (hq.append hy))).iff (fun _ => and_congr_right fun hx => hw _ hx _)

end Pieces

end SharpPeriods.Diagram.Charted

end

/-!
## Pairing for the supplied chart cocycles

Regularity, the cocycle equation and the
identification with any given de Rham data
are needed only on the selected slots.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles.Size SharpPeriods.Triangulating

namespace SharpPeriods.Diagram.Charted

variable {a N j b m r : ℕ}

structure Sections (a : ℕ) where
  shape : Shape
  scheme : Scheme shape a
  dimension : ℕ
  forms : Forms scheme.coords
  used : Set (RealSpace a)
  valid : used ⊆ scheme.valid
  equations : ∀ t ∈ used, forms.Cocycle t dimension

namespace Sections

variable (S : Sections a)

def Semi := ∃ N j, S.scheme.Bounded S.dimension N j

theorem existence (h : S.Semi) {t : RealSpace a} (ht : t ∈ S.used) :
    ∃! v : (S.scheme.bundle.fiber t).H S.dimension → ℂ, S.forms.ambient.Evaluates t S.dimension v := by
  obtain ⟨N,j,hS⟩ := h
  exact Forms.pairing hS.geometry S.forms (S.valid ht) (S.equations t ht)

def pairing : Pairing a where
  shape := S.shape
  bundle := S.scheme.bundle
  dimension := S.dimension
  value t := by
    classical
    exact if h : S.Semi ∧ t ∈ S.used then (S.existence h.1 h.2).choose else fun _ => 0

theorem evaluates (h : S.Semi) {t : RealSpace a} (ht : t ∈ S.used) :
    S.forms.ambient.Evaluates t S.dimension (S.pairing.value t) := by
  simp only [pairing,dite_eq_left (And.intro h ht)]
  exact (S.existence h ht).choose_spec.1

structure Bounded (N j : ℕ) : Prop where
  scheme : S.scheme.Bounded S.dimension N j
  forms : S.forms.Bounded S.dimension N j

variable {S}

def Bounded.input (h : S.Bounded N j) : Input S.pairing N (j+44) :=
  ⟨h.scheme.geometry,S.forms,h.forms.widen (by omega)⟩

theorem Bounded.computes (h : S.Bounded N j) {t : RealSpace a} (ht : t ∈ S.used) :
    h.input.Computes t :=
  ⟨S.valid ht,(S.equations t ht).regular,S.evaluates ⟨_,_,h.scheme⟩ ht⟩

end Sections

def Given (j : ℕ) : DataClass := fun {_ a _ N _} Z =>
  ∃ S : Sections a, S.Bounded N j ∧ Z.pairing = S.pairing ∧ ∀ y ∈ Z.domain, suffix y ∈ S.used

theorem Given.admits {Z : Branch b a m N r} (h : Given j Z) : Admits (j+44) Z := by
  obtain ⟨S,hS,he,hu⟩ := h
  unfold Admits
  rw [he]
  exact ⟨hS.input,fun y hy => hS.computes (hu y hy)⟩

end SharpPeriods.Diagram.Charted