module

public import PeriodDiagram.Expansion
public import PeriodDiagram.Branch
public import PeriodDiagram.Tangent

@[expose] public section

/-!
# Comparison with a moving diagram cycle

Only an individual initial class is needed.
The bounds on the representatives are uniform
over all complex classes in that fiber.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Volumes SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram

variable {G : Shape} {a k d N : ℕ} {B : Bundle G (RealSpace a)} {U : Set (RealSpace a)}
    {F : Coordinates B}

def System.Description.Spans {D : System G} (R : D.Description) (k d : ℕ) : Prop :=
  ∀ v : D.H k, ∃ x : D.cycles k, R.Fits x.val d ∧ D.project k x = v

theorem System.Description.spans {D : System G} (R : D.Description) (h : D.Cancel)
    (u : ℕ → ℕ) (hb : R.NodeCycles k N) (hp : R.Plan k N u) (hu : ∀ n ≤ k, u n ≤ d) :
    R.Spans k d := by
  intro v
  obtain ⟨x,rfl⟩ := D.project_surjective k v
  obtain ⟨y,hy,he,hd⟩ := R.normalized h u hb hp hu x.2
  exact ⟨⟨y,hy⟩,hd,(D.class_eq k).mpr he.symm⟩

theorem System.Description.Spans.widen {D : System G} {R : D.Description} (h : R.Spans k N)
    (hd : N ≤ d) : R.Spans k d := by
  intro v
  obtain ⟨x,hx,he⟩ := h v
  exact ⟨x,hx.widen hd,he⟩

structure Piece (F : Coordinates B) (U : Set (RealSpace a)) (d : ℕ) where
  joint : B.Joint (Subtype.val : U → _)
  cancel : (B.pull _ joint).Cancel
  homs : B.homs (p := (Subtype.val : U → _))
  signs : Signs U d
  graphs : ∀ i, Graph d 0 (F.atTime U i) (F.homotopy homs i)

namespace Piece

variable (S : Piece F U d) {ω : Forms F}

def widen {q : ℕ} (hq : d ≤ q) : Piece F U q where
  joint := S.joint
  cancel := S.cancel
  homs := S.homs
  signs := S.signs.mono hq
  graphs i := (S.graphs i).bound hq

theorem compare (hF : F.Small k N) (hd : Room k N d) (ha : F.Maps U d) (hw : ω.Regular k U d)
    (u : U) (v : (B.fiber u.val).H k) (hv : (F.node u.val).Spans k d) :
    ∃ E : Expansion ω S.joint k (Coordinates.motionCost d k),
      ∀ (w : U) (z : (B.fiber w.val).H k), (B.into S.joint u).classes k v = (B.into S.joint w).classes k z →
      ∀ L, ω.Evaluates w.val k L → L z = E.value w.val := by
  let _ := hd.fact
  have ht : d ≤ Coordinates.motionCost d k := price.start _
  have hN : N ≤ Coordinates.motionCost d k := (Nat.le_add_right _ _).trans (hd.size.trans ht)
  obtain ⟨x,hx,rfl⟩ := hv v
  have hh := B.moved S.joint S.homs S.cancel x.2
  have hq := Coordinates.motion_cost S.joint S.homs hF hd ha S.signs S.graphs u x.2.1 hx
  let E : Expansion ω S.joint k (Coordinates.motionCost d k) :=
    ⟨hF.degree.trans hN,fun i => (Nat.le_add_left _ _).trans ((hF.size i).trans hN),
      hw.restrict Subset.rfl ht,_,hh.1.1,hh.2.1,hq⟩
  refine ⟨E,fun w z hz L hL => ?_⟩
  rw [← B.moved_unique S.joint u S.homs S.cancel x w z hz,E.computes w]
  exact hL _ (F.restrict_tame S.joint hh.2.1 hq w)

end Piece

end SharpPeriods.Diagram

end

/-!
## Geometric input for periods presented by diagrams

The sign budgets on the diagram are fixed. The
parameter relation, including all cuts, carries
a separate variable degree.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Volumes SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Cycles.Chains SharpLN.Delineation

namespace SharpPeriods.Diagram

variable {G : Shape} {b a k m N d r : ℕ} {B : Bundle G (RealSpace a)}

structure Geometry (B : Bundle G (RealSpace a)) (k N : ℕ) where
  coords : Coordinates B
  small : coords.Small k N
  valid : Set (RealSpace a)
  guard : Signs valid N
  locus : ∀ i, Signs ((coords.frame i).incidence (B.locus i)) N
  maps : coords.Maps valid N
  cancel : ∀ t ∈ valid, (B.fiber t).Cancel

def Geometry.Cover (T : Geometry B k N) (d : ℕ) := ∃ s : Finset (RPoly a),
    ListBound s d ∧ ∀ t ∈ T.valid, ∃ U, U ⊆ T.valid ∧
      (∀ x, Agrees s t x → x ∈ U) ∧ Nonempty (Piece T.coords U d)

structure Input (L : Pairing a) (N : ℕ) where
  data : Geometry L.bundle L.dimension N
  forms : Forms data.coords
  regular : forms.Regular L.dimension data.valid N
  evaluates : ∀ t ∈ data.valid, forms.Evaluates t L.dimension (L.value t)

def Embedded : DataClass := fun {_ _ _ N _} Z =>
  ∃ T : Input Z.pairing N, ∀ y ∈ Z.domain, suffix y ∈ T.data.valid

def termCost (d N : ℕ) := (N+1)*((N+1)*Coordinates.motionCost d N)

attribute [local irreducible] price

theorem term_bounds (hk : k ≤ N) (hc : G.count ≤ N) (hd : Room k N d) :
    let q := Coordinates.motionCost d k
    N ≤ d ∧ d ≤ q ∧ q ≤ termCost d N ∧ (k+1)*(G.count*q) ≤ termCost d N := by
  let _ := hd.fact
  have he : Coordinates.motionCost d k ≤ Coordinates.motionCost d N :=
    price.mono (by omega : 3+17*(k+1) ≤ 3+17*(N+1))
  exact ⟨(Nat.le_add_right ..).trans hd.size,price.start _,
    he.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos N)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos N))),
    Nat.mul_le_mul (Nat.succ_le_succ hk) (Nat.mul_le_mul (hc.trans (Nat.le_succ _)) he)⟩

variable {Z : Branch b a m N r} (T : Input Z.pairing N)

theorem Input.price {P : ℕ → ℕ} (hp : IntegralBound P) (hm : Monotone P) (hd : Room Z.pairing.dimension N d)
    (hv : ∀ y ∈ Z.domain, suffix y ∈ T.data.valid)
    (hc : T.data.Cover d) (hr : ∀ t ∈ T.data.valid, (T.data.coords.node t).Spans Z.pairing.dimension d) :
    Z.Price (Cycles.chainCost P (termCost d N)) := by
  obtain ⟨s,hs,hS⟩ := hc
  obtain ⟨hN,hq,he,hj⟩ := term_bounds T.data.small.degree T.data.small.nodes hd
  have hA := Cycles.chainCost_large P (termCost d N)
  apply Z.price (by omega) (hs.mono (by omega))
  intro y hy
  obtain ⟨U,hU,hx,⟨S⟩⟩ := hS _ (hv y hy)
  have hy' : suffix y ∈ U := hx _ (fun _ _ => Iff.rfl)
  obtain ⟨c,hc⟩ := Z.continued y hy
  obtain ⟨E,hE⟩ := S.compare T.data.small hd (T.data.maps.restrict hU hN) (T.regular.restrict hU hN)
    ⟨suffix y,hy'⟩ c (hr _ (hv y hy))
  have hb := Z.dimension
  have hz := Z.coordinates
  obtain ⟨R,hR,hval⟩ := E.cost hp hm Z.out (b := b) (by omega) (by omega) he hj
  refine ⟨R,hR,?_⟩
  rintro z ⟨γ,hγ⟩ v
  obtain ⟨w,hw,heq⟩ := hc z γ (fun i => ⟨(hγ i).1,(hγ i).2.1⟩)
  have ht : ∀ i, suffix (γ i) ∈ U := fun i => hx _ (fun p hm' => ((hγ i).2.2 p hm').1)
  have hz' : suffix z ∈ U := by simpa using ht 1
  have hk := Bundle.Travels.project Z.pairing.bundle (γ.map continuous_suffix) Z.pairing.dimension S.joint hy' hz' ht hw
  have hu := hE ⟨suffix z,hz'⟩ w hk _ (T.evaluates _ (hU hz'))
  have hscalar : Z.scalar z = E.value (suffix z) := heq.symm.trans hu
  change v = (fun i => Z.out i (Z.scalar z)) ↔ _
  rw [hscalar]
  exact (hval _ hz' _).symm

end SharpPeriods.Diagram