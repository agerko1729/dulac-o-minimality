module

public import PeriodGeometry.Model
public import PeriodGeometry.ChartSigns
import SharpLN.OrdinarySigns

@[expose] public section

/-!
# Incidence in an implicitly selected algebraic chart

Use auxiliary complex coordinates for the selected point.
Test the ball, inversion equations and rational image
equations with denominators cleared.
-/

noncomputable section

set_option autoImplicit false

open Set SharpLN SharpLN.LN SharpLN.Formula SharpPeriods.Boxes SharpPeriods.Horizontal MvPolynomial

namespace SharpPeriods.AlgebraicChart

variable {k j n m a r l d b K : ℕ}

def baseMap (f : Fin j → Fraction k) (x : RealSpace k) := point f (liftReal x)

def regularBase (f : Fin j → Fraction k) (U : Set (RealSpace k)) : Prop :=
  ∀ x ∈ U, ∀ i, (f i).regular (liftReal x)

def degreeBound (f : Fin j → Fraction m) (b : ℕ) : Prop :=
  ∀ i, (f i).num.totalDegree ≤ b ∧ (f i).den.totalDegree ≤ b

namespace Incidence

abbrev ambient (k n m : ℕ) := (k+(n+n))+(m+m)

def outer (w : RealSpace (ambient k n m)) : RealSpace (k+(n+n)) := front (Nat.le_add_right ..) w

def input (w : RealSpace (ambient k n m)) : RealSpace k := front (Nat.le_add_right ..) (outer w)

def source (w : RealSpace (ambient k n m)) : Space n := Grid.join (outer w)

def value (w : RealSpace (ambient k n m)) : Space m := Grid.join w

theorem input_poly (i : Fin k) : PolyOnReal (fun w : RealSpace (ambient k n m) => liftReal (input w) i) 1 :=
  PolyOnReal.coord _

theorem source_poly (i : Fin n) : PolyOnReal (fun w : RealSpace (ambient k n m) => source w i) 1 :=
  PolyOnReal.pair _ _

theorem value_poly (i : Fin m) : PolyOnReal (fun w : RealSpace (ambient k n m) => value w i) 1 :=
  PolyOnReal.pair _ _

theorem input_budget {U : Set (RealSpace k)} (hu : FiberDescent.SignBudget id U d) :
    FiberDescent.SignBudget id (input (n := n) (m := m) ⁻¹' U) d :=
  SharpLN.Ordinary.budget_affine hu (fun i => X ((i.castAdd (n+n)).castAdd (m+m))) (by simp)
    fun _ _ => eval_X _

def agrees (p : Fin j → Fraction m) (f : Fin j → Fraction k) (x : RealSpace k) (y : Space m) : Prop :=
  ∀ i, eval (liftReal x) (f i).num * eval y (p i).den = eval y (p i).num * eval (liftReal x) (f i).den

theorem agrees_iff {p : Fin j → Fraction m} {f : Fin j → Fraction k} {x : RealSpace k} {y : Space m}
    (hp : ∀ i, (p i).regular y) (hf : ∀ i, (f i).regular (liftReal x)) :
    agrees p f x y ↔ baseMap f x = point p y := by
  rw [funext_iff]
  exact forall_congr' fun i => (div_eq_div_iff (hf i) (hp i)).symm

theorem agrees_budget {p : Fin j → Fraction m} {f : Fin j → Fraction k}
    (hp : degreeBound p b) (hf : degreeBound f b) :
    FiberDescent.SignBudget id {w : RealSpace (ambient k n m) | agrees p f (input w) (value w)}
      (j+j+(b+b)) := by
  apply PolyOnReal.equations
  · intro i
    exact ((PolyOnReal.poly input_poly _).mono (hf i).1).mul ((PolyOnReal.poly value_poly _).mono (hp i).2)
  · intro i
    exact ((PolyOnReal.poly value_poly _).mono (hp i).1).mul ((PolyOnReal.poly input_poly _).mono (hf i).2)

theorem selector_budget {V : Set (Space n)} {S : Selector n m V} (hk : S.small K) :
    FiberDescent.SignBudget id {w : RealSpace (ambient k n m) |
      evaluate S.equations (value w) = evaluate S.target (source w)} (m+m+K) := by
  simp only [funext_iff]
  exact PolyOnReal.equations (fun i => (PolyOnReal.poly value_poly _).mono (hk i).1.1)
    (fun i => (PolyOnReal.poly source_poly _).mono (hk i).2.1)

end Incidence

namespace Affine.Model

open Incidence

variable {A : Affine n a} {B : Horizontal.Ordinary j r}
  (P : A.Model B l) (D : A.Disc) (f : Fin j → Fraction k) (U : Set (RealSpace k))

def incidence : Set (RealSpace (ambient k n (n+a))) :=
  {w | input w ∈ U ∧ value w ∈ Metric.ball D.center D.R ∧
    evaluate A.eqs (value w) = evaluate (A.targets D.center D.ρ D.order) (source w) ∧
    agrees P.map f (input w) (value w)}

def relation := outer '' P.incidence D f U

def incidenceCap (m j d b K : ℕ) := d + ((m+2)+((m+m+K)+(j+j+(b+b))))

def relationCap (k n a j d b K : ℕ) :=
  Delineation.price (ambient k n (n+a)) (incidenceCap (n+a) j d b K)

theorem relation_budget (hU : FiberDescent.SignBudget id U d)
    (hp : degreeBound P.map b) (hf : degreeBound f b) (hD : D.selector.small K) :
    FiberDescent.SignBudget id (P.relation D f U) (relationCap k n a j d b K) := by
  unfold relation relationCap outer
  apply project_signs
  exact SharpLN.Ordinary.budget_inter (input_budget hU)
    (SharpLN.Ordinary.budget_inter (ball_signs D.center D.R D.radius)
      (SharpLN.Ordinary.budget_inter (selector_budget hD) (agrees_budget hp hf)))

theorem relation_iff (hF : regularBase f U) (x : RealSpace k) {z : Space n}
    (hz : z ∈ regularDisc n D.s 1) :
    Fin.append x (Grid.split z) ∈ P.relation D f U ↔ x ∈ U ∧ baseMap f x = (P.chart D).map z := by
  have h := to_large D (by norm_num) hz
  have hP := P.map_regular _ (D.into_good h)
  constructor
  · rintro ⟨w,⟨hx,hw,he,hm⟩,hxy⟩
    have ei : input w = x := by rw [input,hxy,front_app]
    have ez : source w = z := by rw [source,hxy,Grid.join_split]
    rw [ei] at hx hm
    rw [ez] at he
    have ev : value w = D.lift z := D.selector.unique _ h.1 _ hw he
    rw [ev] at hm
    exact ⟨hx,(agrees_iff hP (hF _ hx)).mp hm⟩
  · rintro ⟨hx,he⟩
    let w := Fin.append (Fin.append x (Grid.split z)) (Grid.split (D.lift z))
    have hxy : outer w = Fin.append x (Grid.split z) := front_app _ _
    refine ⟨w,?_,hxy⟩
    have ei : input w = x := by rw [input,hxy,front_app]
    have ez : source w = z := by rw [source,hxy,Grid.join_split]
    have ev : value w = D.lift z := Grid.join_split _ _
    simp only [incidence,mem_ofPred_eq,ei,ez,ev]
    exact ⟨hx,D.within h.1,D.equation h.1,(agrees_iff hP (hF _ hx)).mpr he⟩

end Affine.Model

end SharpPeriods.AlgebraicChart

end

/-!
## Constructing an atlas from compact parts of algebraic charts

Allow different dimensions and numbers of presentation rows
on different charts. Regular lifts on the compact parts need
only cover a dense subset of the parameter domain.
-/

noncomputable section

set_option autoImplicit false

open Set SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal

namespace SharpPeriods.AlgebraicChart

variable {k j n m a r l d b K t v h : ℕ}

structure Input (k j d b : ℕ) where
  source : Set (RealSpace k)
  map : Fin j → Fraction k
  regular : regularBase map source
  degrees : degreeBound map b
  signs : FiberDescent.SignBudget id source d

namespace Affine.Model

variable {A : Affine n a} {B : Horizontal.Ordinary j r}
  (P : A.Model B l) (D : A.Disc) (I : Input k j d b)

def patch (hr : P.Circles) (hp : degreeBound P.map b) (hk : P.Profile D K) :
    Patch B I.source (baseMap I.map) where
  n := n
  s := D.s
  l := l
  m := length n a l
  d := degreeCap n a K
  L := normCap n a l K
  D := relationCap k n a j d b K
  chart := P.chart D
  rows := P.presentation D
  recover := P.recover
  identity := P.recovers D
  coefficients := P.system D hk
  left := P.coefficients D hk
  circle := hr D
  relation := P.relation D I.map I.source
  signs := P.relation_budget D _ _ I.signs hp I.degrees hk.selector
  maps := fun x _ hz hx => (P.relation_iff D _ _ I.regular x hz).mp hx

theorem patch_lift (hr : P.Circles) (hp : degreeBound P.map b) (hk : P.Profile D K)
    {x : RealSpace k} (hx : x ∈ I.source) {y : Space (n+a)} (hy : y ∈ A.good) (hi : y ∈ D.inner)
    (he : baseMap I.map x = point P.map y) : x ∈ (P.patch D I hr hp hk).source := by
  obtain ⟨z,hz,h⟩ := D.represents hy hi
  refine ⟨z,hz,(P.relation_iff D _ _ I.regular x hz).mpr ⟨hx,?_⟩⟩
  change baseMap I.map x = point P.map (D.lift z)
  rwa [h]

end Affine.Model

structure Part (B : Horizontal.Ordinary j r) (b : ℕ) where
  n : ℕ
  a : ℕ
  l : ℕ
  chart : Affine n a
  model : chart.Model B l
  degrees : degreeBound model.map b
  circles : model.Circles
  compact : Set (Space (n+a))
  isCompact : IsCompact compact
  sub : compact ⊆ chart.part

variable {B : Horizontal.Ordinary j r}

namespace Part

variable (P : Part B b)

def image := point P.model.map '' (P.compact ∩ P.chart.good)

structure Selection (K : ℕ) where
  discs : Finset P.chart.Disc
  cover : P.compact ⊆ ⋃ D ∈ discs, D.inner
  bounds : ∀ D ∈ discs, P.model.Profile D K

def Selection.enlarge {P : Part B b} (S : P.Selection K) {T : ℕ} (ht : K ≤ T) : P.Selection T :=
  ⟨S.discs,S.cover,fun D hD => (S.bounds D hD).mono ht⟩

theorem exists_selection : ∃ K, Nonempty (P.Selection K) := by
  classical
  obtain ⟨s,hs⟩ := Affine.compact_cover P.isCompact P.sub
  choose J h using P.model.profile_exists
  exact ⟨s.sup J,⟨s,hs,fun D hD => (h D).mono (Finset.le_sup (f := J) hD)⟩⟩

end Part

structure Family (B : Horizontal.Ordinary j r) (I : Input k j d b) (t : ℕ) where
  part : Fin t → Part B b
  dense : I.source ⊆ closure (I.source ∩ (baseMap I.map ⁻¹' ⋃ i, (part i).image))

namespace Family

variable {I : Input k j d b} (A : Family B I t)

def Select (K : ℕ) := ∀ i, (A.part i).Selection K

theorem exists_select : ∃ K, Nonempty (A.Select K) := by
  choose J h using fun i => (A.part i).exists_selection
  exact ⟨Finset.univ.sup J,⟨fun i => (Classical.choice (h i)).enlarge (Finset.le_sup (f := J) (Finset.mem_univ i))⟩⟩

namespace Select

variable {A} (S : A.Select K)

abbrev Label := Σ i, {D // D ∈ (S i).discs}

def count := Fintype.card S.Label

def localPatch (i : S.Label) : Patch B I.source (baseMap I.map) :=
  (A.part i.1).model.patch i.2.val I (A.part i.1).circles (A.part i.1).degrees ((S i.1).bounds _ i.2.property)

def atlas : Atlas B I.source (baseMap I.map) S.count where
  patch := fun x => S.localPatch ((Fintype.equivFin S.Label).symm x)
  dense := by
    refine A.dense.trans (closure_mono ?_)
    rintro x ⟨hx,hi⟩
    obtain ⟨i,y,⟨hy,hg⟩,he⟩ := mem_iUnion.mp hi
    obtain ⟨D,hD,hh⟩ := mem_iUnion₂.mp ((S i).cover hy)
    let q : S.Label := ⟨i,⟨D,hD⟩⟩
    refine mem_iUnion.mpr ⟨Fintype.equivFin S.Label q,?_⟩
    rw [Equiv.symm_apply_apply]
    exact (A.part i).model.patch_lift D I _ _ _ hx hg hh he.symm

end Select

/-- Simultaneous bound for all real horizontal solutions and
all pairings of a given shape. -/
theorem graph_cost (A : Family B I t) (v h : ℕ) :
    ∃ F D, ∀ (Q : Pairing k r v h) (X : RealSpace k → Horizontal.Vector r),
      Q.regular I.source → B.RealSolution I.source (baseMap I.map) X →
      Psi ((v+v)+k) (valueGraph I.source (Q.value X)) F D := by
  obtain ⟨K,⟨S⟩⟩ := A.exists_select
  exact ⟨_,_,fun Q _ hQ Y => S.atlas.sign_cost Q Y hQ I.signs⟩

end Family

end SharpPeriods.AlgebraicChart