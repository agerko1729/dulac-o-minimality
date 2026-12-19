module

public import PeriodDiagram.Periods
public import PeriodIntrinsic.Represent
public import PeriodIntrinsic.ScalarDef

@[expose] public section

/-!
# Local coordinate forms on a finite diagram

The charts supply a realization of each homogeneous
component only on the slots used. It need not be
semialgebraic in ambient coordinates.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating
open scoped Classical

namespace SharpPeriods.Diagram.Charted

variable {a n m q : ℕ} {S : Set (RealSpace m)}

def chooseValue (A : Intrinsic.Atlas a n m) (t : RealSpace a) (f : Intrinsic.Test S q) : Form n q ℂ :=
  if h : ∃ j, f.atPoint ∈ (A.chart j).patch t then (A.chart h.choose).value t f else 0

def chooseBoundary (n : ℕ) (A : Intrinsic.Atlas a n.pred m) (t : RealSpace a) (f : Intrinsic.Test S q) : Form n q ℂ :=
  if h : ∃ j, f.atPoint ∈ (A.chart j).patch t then Intrinsic.Atlas.boundary n A h.choose t f else 0

theorem value_eq {A : Intrinsic.Atlas a n m} {t : RealSpace a} (hr : A.Regular t S)
    (f : Intrinsic.Test S q) :
    chooseValue A t f = f.restrict (A.sectionAt t S f.atPoint) := by
  have h := hr.cover _ f.mem
  rw [chooseValue,dite_eq_left h]
  exact (hr.realizes.value f h.choose_spec).symm

theorem boundary_eq {A : Intrinsic.Atlas a n.pred m} {t : RealSpace a} (hr : n ≠ 0 → A.Regular t S)
    (f : Intrinsic.Test S q) :
    chooseBoundary n A t f = f.restrict (Stokes.primitive n (A.sectionAt t S) f.atPoint) := by
  by_cases hn : n = 0
  · subst n
    unfold chooseBoundary
    split <;> ext <;> rfl
  · have h := (hr hn).cover _ f.mem
    rw [chooseBoundary,dite_eq_left h]
    exact ((hr hn).realizes.boundary (hr hn) f h.choose_spec).symm

variable {G : Shape} {B : Bundle G (RealSpace a)} (F : Coordinates B) (t : RealSpace a)
    {i j : G.Node}

def Forms := ∀ n i, Intrinsic.Atlas a n (F.dim i)

def test (g : RealSpace n → (B.fiber t).X i) (x : RealSpace n) (hg : ContDiffAt ℝ ⊤ ((F.place t i) ∘ g) x) :
    Intrinsic.Test (range (F.place t i)) n :=
  ⟨(F.place t i) ∘ g,x,hg,Filter.Eventually.of_forall (fun _ => mem_range_self _)⟩

namespace Forms

variable {F} (A : Forms F) (k : ℕ)

def ambient : Diagram.Forms F := fun n i z =>
  (A n i).sectionAt (initial z) (range (F.place (initial z) i)) (suffix z)

theorem field (n : ℕ) (i : G.Node) :
    A.ambient.field t n i = (A n i).sectionAt t (range (F.place t i)) := by
  funext y
  unfold Diagram.Forms.field ambient
  rw [initial_append,suffix_append]

def Regular := ∀ n i, n+G.level i = k → (A n i).Regular t (range (F.place t i))

def equation (g : RealSpace n → (B.fiber t).X j) (x : RealSpace n)
    (hg : ContDiffAt ℝ ⊤ ((F.place t j) ∘ g) x)
    (he : ∀ i e, ContDiffAt ℝ ⊤ ((F.place t i) ∘ (B.map i j e t) ∘ g) x) :=
  G.sign j * chooseBoundary n (A n.pred j) t (test F t g x hg) (frame n) +
    ∑ i, ∑ e, G.weight i j e * chooseValue (A n i) t
      (test F t ((B.map i j e t) ∘ g) x (he i e)) (frame n)

structure Cocycle : Prop where
  regular : A.Regular t k
  identity : ∀ n i, n+G.level i = k+1 → ∀ (g : RealSpace n → (B.fiber t).X i) x hg he,
    A.equation t g x hg he = 0

end Forms

end SharpPeriods.Diagram.Charted

end

/-!
## Gluing the cocycle identity

Differentiation of a glued realization agrees with
differentiation in the supplied charts after pullback
to the tested germs.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating

namespace SharpPeriods.Diagram.Charted.Forms

variable {G : Shape} {a k n : ℕ} {B : Bundle G (RealSpace a)} {F : Coordinates B}
    {t : RealSpace a} {A : Forms F} (h : A.Regular t k) {j : G.Node}

include h in
theorem Regular.smooth : A.ambient.Smooth t k := by
  intro m i hm y
  rw [field]
  exact (h m i hm).realizes.smooth _ (mem_range_self _)

include h in
theorem Regular.compute (hn : n+G.level j = k+1) (g : RealSpace n → (B.fiber t).X j) (x : RealSpace n)
    (hg : ContDiffAt ℝ ⊤ ((F.place t j) ∘ g) x)
    (he : ∀ i e, ContDiffAt ℝ ⊤ ((F.place t i) ∘ (B.map i j e t) ∘ g) x) :
    A.equation t g x hg he = A.ambient.pull t n j g x := by
  have hv : n ≠ 0 → (A n.pred j).Regular t (range (F.place t j)) := by
    intro hp
    apply h
    rw [Nat.pred_eq_sub_one]
    omega
  have hs (i : G.Node) (e : G.Edge i j) : (A n i).Regular t (range (F.place t i)) := by
    have := G.order i j e
    exact h _ _ (by omega)
  unfold equation Diagram.Forms.pull Diagram.Forms.derivative
  rw [boundary_eq hv,field]
  apply congrArg₂ (· + ·) rfl
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun e _ => ?_)
  rw [value_eq (hs i e),field]
  rfl

theorem Cocycle.realizes (h : A.Cocycle t k) : A.ambient.Cocycle t k :=
  ⟨h.regular.smooth,fun _ _ hn g x hg he => (h.regular.compute hn g x hg he).symm.trans (h.identity _ _ hn g x hg he)⟩

variable {N : ℕ} (T : Geometry B k N) (L : Forms T.coords)

theorem pairing (ht : t ∈ T.valid) (h : L.Cocycle t k) :
    ∃! v : (B.fiber t).H k → ℂ, L.ambient.Evaluates t k v :=
  T.pairing t ht _ h.realizes

end SharpPeriods.Diagram.Charted.Forms

end

/-!
## Unrestricted fiberwise coefficient fields

Geometric transport is independent of the forms.
Read each simplex separately, so a comparison
needs its coefficients only at the chosen slot.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating
open SharpPeriods.Cycles.Chains
open scoped Classical

namespace SharpPeriods.Diagram.Charted

variable {G : Shape} {a k d N : ℕ} {B : Bundle G (RealSpace a)} {F : Coordinates B}
    {U : Set (RealSpace a)} (h : B.Joint (Subtype.val : U → _))

structure Moving (F : Coordinates B) (h : B.Joint (Subtype.val : U → _)) (k d : ℕ) where
  z : (B.families h).Total
  grade : z ∈ (B.families h).grade k
  correct : z ∈ (B.carried h).all
  fits : (F.family h).Fits z d

namespace Moving

variable {h} (E : Moving F h k d)

abbrev Index := Σ n : Fin (k+1), Σ i : G.Node, (E.z n.val i).support

theorem count : Fintype.card E.Index ≤ (k+1)*(G.count*d) := by
  simp only [Index,Fintype.card_sigma,Fintype.card_coe]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun (n : Fin (k+1)) _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => (E.fits n.val i).count))
  simpa using ht

def weight (x : E.Index) := E.z x.1.val x.2.1 x.2.2

theorem inhabited (x : E.Index) : x.1.val+G.level x.2.1 = k := by
  by_contra hn
  have he := Finsupp.mem_support_iff.mp x.2.2.2
  exact he (congrArg (fun c : Chains.Chain ((B.families h).X x.2.1) x.1.val => c x.2.2.val) (E.grade _ _ hn))

def simplexMap (x : E.Index) := F.read h x.2.2.val

theorem graph (x : E.Index) :
    Signs (mapGraph (box U (simplex x.1.val)) (E.simplexMap x)) d :=
  F.read_graph h _ (E.correct _ _ x.2.2.2) ((E.fits _ _).belongs x.2.2.2)

theorem continuous (x : E.Index) (u : U) : ContinuousOn (Jet.slice (E.simplexMap x) u.val) (simplex x.1.val) := by
  rw [simplexMap,F.read_slice h _ (E.correct _ _ x.2.2.2) u]
  exact sample_continuous _

theorem maps (x : E.Index) (u : U) : MapsTo (Jet.slice (E.simplexMap x) u.val)
    (simplex x.1.val) (range (F.place u.val x.2.1)) := by
  rw [simplexMap,F.read_slice h _ (E.correct _ _ x.2.2.2) u]
  exact fun _ _ => mem_range_self _

variable (ω : Diagram.Forms F)

def integral (x : E.Index) (t : RealSpace a) :=
  simplexIntegral (Jet.slice (E.simplexMap x) t) (ω.field t x.1.val x.2.1)

def value (t : RealSpace a) := ∑ x : E.Index, E.weight x * E.integral ω x t

theorem term (x : E.Index) (u : U) :
    E.integral ω x u.val = ω.cochain u.val _ _ (B.sliceMap h u _ _ (atom x.2.2.val)) := by
  have hs := E.correct _ _ x.2.2.2
  rw [integral,simplexMap,F.read_slice h _ hs u,B.slice_atom h u _ hs,Diagram.Forms.cochain,extend_atom]
  rfl

theorem row (u : U) (n : Fin (k+1)) (i : G.Node) :
    ∑ σ : (E.z n.val i).support, E.weight ⟨n,i,σ⟩ * E.integral ω ⟨n,i,σ⟩ u.val =
    ω.cochain u.val n i (B.restrict h u E.z n i) := by
  let L := (ω.cochain u.val n i).comp (B.sliceMap h u n i)
  simp only [term,weight]
  change (∑ σ : (E.z n.val i).support, E.z n.val i σ.val * L (atom σ.val)) = L (E.z n.val i)
  rw [Finset.sum_coe_sort _ (fun σ => E.z n.val i σ * L (atom σ))]
  simp only [← smul_eq_mul,← map_smul,← map_sum,sum_atoms]

theorem computes (u : U) : E.value ω u.val = (ω.cochain u.val).total k (B.restrict h u E.z) := by
  unfold value
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_sigma,E.row ω u]
  exact Fin.sum_univ_eq_sum_range (fun n => (ω.cochain u.val).column n (B.restrict h u E.z n)) (k+1)

end Moving

variable (S : Piece F U d)

theorem compare (hF : F.Small k N) (hd : Room k N d) (ha : F.Maps U d)
    (u : U) (v : (B.fiber u.val).H k) (hv : (F.node u.val).Spans k d) :
    ∃ E : Moving F S.joint k (Coordinates.motionCost d k), ∀ (ω : Diagram.Forms F)
      (w : U) (z : (B.fiber w.val).H k), (B.into S.joint u).classes k v = (B.into S.joint w).classes k z →
      ∀ L, ω.Evaluates w.val k L → L z = E.value ω w.val := by
  obtain ⟨x,hx,rfl⟩ := hv v
  have hh := B.moved S.joint S.homs S.cancel x.2
  have hq := Coordinates.motion_cost S.joint S.homs hF hd ha S.signs S.graphs u x.2.1 hx
  let E : Moving F S.joint k (Coordinates.motionCost d k) := ⟨_,hh.1.1,hh.2.1,hq⟩
  refine ⟨E,fun ω w z hz L hL => ?_⟩
  rw [← B.moved_unique S.joint u S.homs S.cancel x w z hz,E.computes ω w]
  exact hL _ (F.restrict_tame S.joint hh.2.1 hq w)

end SharpPeriods.Diagram.Charted

end

/-!
## Local chart densities of the transported chain

Each scalar integral agrees on the selected slots.
No description of that subset is required.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating
open scoped Classical

namespace SharpPeriods.Diagram.Charted

variable {G : Shape} {a k d N j : ℕ} {B : Bundle G (RealSpace a)} {F : Coordinates B}

def Forms.Bounded (A : Forms F) (k N j : ℕ) :=
  ∀ n i, n+G.level i = k → (A n i).Bounded N j

theorem Forms.Bounded.widen {A : Forms F} {l : ℕ} (h : A.Bounded k N j) (he : j ≤ l) :
    A.Bounded k N l := fun n i hn => (h n i hn).widen he

namespace Moving

variable {U V : Set (RealSpace a)} {h : B.Joint (Subtype.val : U → _)}
    (E : Moving F h k d) (A : Forms F)

theorem scalar (ha : Fits N j a) (hk : Fits N j k) (hm : ∀ i, Fits N j (F.dim i))
    (hd : Fits N j d) (hA : A.Bounded k N j) (hu : V ⊆ U)
    (hr : ∀ t ∈ V, A.Regular t k) (x : E.Index) (L : ℂ →L[ℝ] ℝ) :
    Intrinsic.Scalar V (fun t => L (E.integral A.ambient x t)) (Counts.upper (j+42) N) := by
  have hx := E.inhabited x
  have hn : Fits N j x.1.val := (Nat.lt_succ_iff.mp x.1.2).trans hk
  refine (hA _ _ hx).simplex L (Low.of_signs (E.graph x) hd) ha hn (hm _) hu (fun t ht => ?_)
  have h' := hr t ht _ _ hx
  let u : U := ⟨t,hu ht⟩
  refine ⟨_,_,h',h'.realizes,E.maps x u,E.continuous x u,?_⟩
  rw [integral,Forms.field]

abbrev length := Fintype.card E.Index

def number := Fintype.equivFin E.Index

def component (i : Fin E.length) := E.integral A.ambient (E.number.symm i)

def coefficient (i : Fin E.length) := E.weight (E.number.symm i)

theorem sum (t : RealSpace a) : ∑ i, E.coefficient i * E.component A i t = E.value A.ambient t :=
  Equiv.sum_comp E.number.symm (fun x => E.weight x * E.integral A.ambient x t)

theorem scalars (ha : Fits N j a) (hk : Fits N j k) (hm : ∀ i, Fits N j (F.dim i))
    (hd : Fits N j d) (hc : Fits N j ((k+1)*(G.count*d))) (hA : A.Bounded k N j) (hu : V ⊆ U)
    (hr : ∀ t ∈ V, A.Regular t k) : Intrinsic.Scalars V (E.component A) (Counts.upper (j+42) N) :=
  ⟨E.count.trans (hc.widen (by omega)),fun _ _ => E.scalar A ha hk hm hd hA hu hr _ _⟩

end Moving

end SharpPeriods.Diagram.Charted