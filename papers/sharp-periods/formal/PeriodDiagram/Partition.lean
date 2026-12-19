module

public import PeriodDiagram.Template
public import PeriodDiagram.Joint
public import PeriodElementary.Hardt

@[expose] public section

/-!
# Refining finitely many parameter subdivisions

The common parameter tests can be used on every
subset where their answers are constant.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating
open SharpLN.Delineation
open scoped Classical

namespace SharpPeriods.Diagram

variable {a m N j l : ℕ}

def Refine (N j : ℕ) (P : Set (RealSpace a) → Prop) := ∃ s : Finset (RPoly a),
  ListBound s (height N j) ∧ ∀ U, U.Nonempty → Uniform s U → P U

namespace Refine

variable {P Q : Set (RealSpace a) → Prop}

theorem widen (h : Refine N j P) (he : j ≤ l) : Refine N l P := by
  obtain ⟨s,hs,hv⟩ := h
  exact ⟨s,hs.mono ((fits_height N j).widen he),hv⟩

theorem mp (h : Refine N j P) (he : ∀ U, U.Nonempty → P U → Q U) : Refine N j Q := by
  obtain ⟨s,hs,hv⟩ := h
  exact ⟨s,hs,fun U hu ha => he U hu (hv U hu ha)⟩

theorem each {ι : Type} [Fintype ι] {P : ι → Set (RealSpace a) → Prop}
    (hc : Fits N j (Fintype.card ι)) (h : ∀ i, Refine N j (P i)) :
    Refine N (j+1) (fun U => ∀ i, P i U) := by
  choose s hs hv using h
  obtain ⟨t,ht,he⟩ := collect s hs hc
  exact ⟨t,ht,fun U hu ha i => hv i U hu (ha.mono (he i))⟩

theorem both (h : Refine N j P) (g : Refine N j Q) : Refine N (j+1) (fun U => P U ∧ Q U) := by
  let R := fun (b : Bool) => if b then P else Q
  have hb : Fits N j (Fintype.card Bool) := by
    rw [Fintype.card_bool]
    exact (Fits.two N).widen (Nat.zero_le j)
  exact (each (P := R) hb (fun b => by cases b <;> assumption)).mp fun _ _ he => ⟨he true,he false⟩

theorem uniform {s : Finset (RPoly a)} (hs : ListBound s (height N j)) : Refine N j (Uniform s) :=
  ⟨s,hs,fun _ _ h => h⟩

theorem predicate {p : RealSpace a → Prop} (h : Low N j p) :
    Refine N j (fun U => ∀ t ∈ U, ∀ u ∈ U, p t ↔ p u) := by
  obtain ⟨s,hs,hb⟩ := h
  exact ⟨s,hb,fun _ _ hu t ht u hv => hs _ _ (hu t ht u hv)⟩

end Refine

variable {X : Type} [TopologicalSpace X]

def ordinary {T : Type} (S : T → Set X) : Cycles.Transport.Bundle T X := ⟨S,fun _ => ∅⟩

def standard (n : ℕ) : Frame (RealSpace n) n := ⟨ContinuousMap.id _,Topology.IsEmbedding.id⟩

def locus {a m : ℕ} (Q : Set (RealSpace (a+m))) (t : RealSpace a) :=
  {y | Fin.append t y ∈ Q}

theorem incidence_eq (Q : Set (RealSpace (a+m))) : (standard m).incidence (locus Q) = Q := by
  ext z
  change suffix z ∈ id '' {y | Fin.append (initial z) y ∈ Q} ↔ z ∈ Q
  rw [image_id,mem_ofPred_eq,append_split]

theorem incidence_empty (F : Frame X m) :
    (F.incidence (fun _ : RealSpace a => ∅)) = ∅ := by ext; simp [Frame.incidence]

abbrev Product (F : Frame X m) (S : RealSpace a → Set X) (U : Set (RealSpace a)) (N j : ℕ) :=
  Triangulating.Labelled F (ordinary S) (fun _ : Empty => S) U N j

theorem products {F : Frame X m} {S : RealSpace a → Set X}
    (hs : Low N j (· ∈ F.incidence S)) (hn : Fits N j (a+m)) :
    Refine N (j+100) (fun U => Nonempty (Product F S U N (j+100))) := by
  have hz : Low N j (· ∈ F.incidence (ordinary S).boundary) := by
    change Low _ _ (· ∈ F.incidence (fun _ => ∅))
    rw [incidence_empty]
    exact Low.always False
  have hI : Fits N j (Fintype.card Empty) := by simp [Size.Fits]
  exact Elementary.hardt hn hI hs hz (fun x => x.elim)

end SharpPeriods.Diagram

end

/-!
## Slot tests for cancellation of arrow composites

Agreement of two composites is a universal statement
on the source and target coordinates. Each graph
uses one block of intermediate coordinates.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating
open SharpLN.Delineation
open scoped Classical

namespace SharpPeriods.Diagram

variable {X Y Z : Type} {r s n : ℕ}

theorem trace_comp {u : X → RealSpace r} {v : Y → RealSpace s} {w : Z → RealSpace n}
    {f : X → Y} {g : Y → Z} (hv : Function.Injective v) (x : RealSpace r) (z : RealSpace n) :
    (∃ y, Trace u (v ∘ f) x y ∧ Trace v (w ∘ g) y z) ↔ Trace u (w ∘ g ∘ f) x z := by
  constructor
  · rintro ⟨_,⟨a,ha,hy⟩,b,hb,hb'⟩
    exact ⟨a,ha,(congrArg (w ∘ g) (hv (hy.trans hb.symm))).trans hb'⟩
  · rintro ⟨a,ha,hb⟩
    exact ⟨_,⟨a,ha,rfl⟩,f a,rfl,hb⟩

theorem trace_eq {u : X → RealSpace r} {v : Y → RealSpace s} {f g : X → Y}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    (∀ z : RealSpace (r+s), Trace u (v ∘ f) (initial z) (suffix z) →
      Trace u (v ∘ g) (initial z) (suffix z)) ↔ f = g := by
  refine ⟨fun h => funext fun x => ?_,fun h => by subst g; exact fun _ ht => ht⟩
  have hh := h (Fin.append (u x) (v (f x)))
  rw [initial_append,suffix_append] at hh
  obtain ⟨y,hy,he⟩ := hh ⟨x,rfl,rfl⟩
  obtain rfl := hu hy
  exact hv he.symm

namespace Geometry

variable {G : Shape} {a k N : ℕ} {B : Bundle G (RealSpace a)} (T : Geometry B k N)
    {i j : G.Node}

def relation (b : G.Two i j) (t : RealSpace a) (z : RealSpace (T.coords.dim j + T.coords.dim i)) :=
  Trace (T.coords.place t j) ((T.coords.place t i) ∘ (B.fiber t).run b) (initial z) (suffix z)

theorem dimension (i j : G.Node) : Fits N 1 (a+(T.coords.dim j+T.coords.dim i)) := by
  rw [← add_assoc]
  exact fits_add (Fits.start (T.small.size j)) (Fits.start ((Nat.le_add_left ..).trans (T.small.size i)))

theorem composite (b : G.Two i j) :
    ∃ S : Set (RealSpace (a+(T.coords.dim j+T.coords.dim i))), Low N 5 (· ∈ S) ∧
      ∀ t ∈ T.valid, ∀ z, Fin.append t z ∈ S ↔ T.relation b t z := by
  obtain ⟨u,e,f⟩ := b
  obtain ⟨Q,hQ,he⟩ := T.maps i u e
  obtain ⟨R,hR,hf⟩ := T.maps u j f
  let m := T.coords.dim i
  let p := T.coords.dim u
  let n := T.coords.dim j
  let S := {w : RealSpace (a+(n+m)) | ∃ y : RealSpace p,
    Fin.append (initial w) (Fin.append (initial (suffix w)) y) ∈ R ∧
    Fin.append (initial w) (Fin.append y (suffix (suffix w))) ∈ Q}
  refine ⟨S,?_,?_⟩
  · have hw := Copy.left (a+(n+m)) p
    have ht := (Copy.left a (n+m)).comp hw
    have hu := (Copy.right a (n+m)).comp hw
    have hx := (Copy.left n m).comp hu
    have hz := (Copy.right n m).comp hu
    have hy := Copy.right (a+(n+m)) p
    have ha := (Low.of_signs hR (Fits.start le_rfl)).copy (ht.append (hx.append hy))
    have hb := (Low.of_signs hQ (Fits.start le_rfl)).copy (ht.append (hy.append hz))
    have hh := fits_add (T.dimension i j)
      ((Fits.start ((Nat.le_add_left _ _).trans (T.small.size u))).widen (by decide : 0 ≤ 1))
    have hc := ((ha.both hb).widen (by decide : 1 ≤ 2)).ex hh
    refine hc.iff (fun w => ?_)
    simp only [S,front_app,back_app]
    rfl
  · intro t ht z
    simp only [S,m,n,p,mem_ofPred_eq,initial_append,suffix_append,hf t ht,he t ht,Coordinates.arrow_iff]
    exact trace_comp (T.coords.place_inj t u) _ _

theorem pattern (b c : G.Two i j) :
    Refine N 9 (fun U => ∀ t ∈ U, ∀ u ∈ U, t ∈ T.valid → u ∈ T.valid →
      (B.fiber t).run b = (B.fiber t).run c → (B.fiber u).run b = (B.fiber u).run c) := by
  obtain ⟨Q,hQ,hb⟩ := T.composite b
  obtain ⟨R,hR,hc⟩ := T.composite c
  have hh := (hQ.implies hR).every ((T.dimension i j).widen (by decide : 1 ≤ 6))
  have he (t) (ht : t ∈ T.valid) : (∀ z, Fin.append t z ∈ Q → Fin.append t z ∈ R) ↔
      (B.fiber t).run b = (B.fiber t).run c := by
    simp only [hb t ht,hc t ht,relation]
    rw [trace_eq (T.coords.place_inj t j) (T.coords.place_inj t i)]
    exact DFunLike.coe_injective.eq_iff
  exact (Refine.predicate hh).mp fun _ _ h t ht u hu hv hw hz =>
    (he u hw).mp ((h t ht u hu).mp ((he t hv).mpr hz))

end Geometry

end SharpPeriods.Diagram

end

/-!
## One subdivision for all diagram data

Each node admits its own product. The arrows are
jointly continuous and their two-step composites
cancel as formal sums over every valid piece.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating
open SharpLN.Delineation
open scoped Classical

namespace SharpPeriods.Diagram.Geometry

variable {G : Shape} {a k N l : ℕ} {B : Bundle G (RealSpace a)} (T : Geometry B k N)

include T in
theorem node_count (j : ℕ) : Fits N j (Fintype.card G.Node) := by
  rw [Fintype.card_fin]
  exact (Fits.start T.small.nodes).widen (Nat.zero_le _)

include T in
theorem edge_count (j : ℕ) (u v : G.Node) : Fits N j (Fintype.card (G.Edge u v)) := by
  rw [Fintype.card_fin]
  exact (Fits.start (T.small.arrows u v)).widen (Nat.zero_le _)

include T in
theorem two_count (u v : G.Node) : Fits N 2 (Fintype.card (G.Two u v)) := by
  rw [Fintype.card_sigma]
  have hh i := fits_mul (T.edge_count 0 u i) (T.edge_count 0 i v)
  refine (Finset.sum_le_sum (g := fun _ => height N 1) (fun i _ => ?_)).trans ?_
  · rw [Fintype.card_prod]; exact hh i
  · simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul]
    exact fits_mul (T.node_count 1) (fits_height N 1)

theorem patterns :
    Refine N 13 (fun U => U ⊆ T.valid → ∀ t ∈ U, ∀ u ∈ U, (B.fiber t).Coarsens (B.fiber u)) := by
  have he (i j) := Refine.each ((T.two_count i j).widen (by decide : 2 ≤ 10)) (fun b =>
    Refine.each ((T.two_count i j).widen (by decide : 2 ≤ 9)) (T.pattern b))
  have hh := Refine.each (T.node_count 12) (fun i => Refine.each (T.node_count 11) (he i))
  exact hh.mp (fun _ _ h hu t ht u hv i j b c => h i j b c t ht u hv (hu ht) (hu hv))

theorem joint_one (i j : G.Node) (e : G.Edge i j) :
    Refine N 101 (fun U => U ⊆ T.valid → Continuous (B.arrow (Subtype.val : U → _) i j e)) := by
  obtain ⟨Q,hQ,he⟩ := T.maps i j e
  let F := standard (T.coords.dim j+T.coords.dim i)
  have hL : Low N 1 (· ∈ F.incidence (Diagram.locus Q)) := by
    rw [show F.incidence (Diagram.locus Q) = Q from incidence_eq _]
    exact Low.of_signs hQ ((Fits.start le_rfl).widen (by decide))
  refine (products hL (T.dimension i j)).mp (fun U hu h hh => ?_)
  obtain ⟨x,hx⟩ := hu
  obtain ⟨L⟩ := h
  have hv : L.chart.Respects (packed Q) := by
    have hv := L.product.domain
    change L.chart.Respects (packed (F.incidence (Diagram.locus Q))) at hv
    rwa [show F.incidence (Diagram.locus Q) = Q from incidence_eq _] at hv
  exact T.coords.arrow_joint e (fun t ht => he t (hh ht)) L.chart hv ⟨x,hx⟩

theorem joint : Refine N 104 (fun U => U ⊆ T.valid → B.Joint (Subtype.val : U → _)) := by
  have he i j := Refine.each (T.edge_count 101 i j) (T.joint_one i j)
  have hh := Refine.each (T.node_count 103) (fun i => Refine.each (T.node_count 102) (he i))
  exact hh.mp (fun _ _ h hu i j e => h i j e hu)

def Products (U : Set (RealSpace a)) :=
  ∀ i, Nonempty (Product (T.coords.frame i) (B.locus i) U N 100)

theorem node_products : Refine N 101 T.Products :=
  Refine.each (T.node_count 100) (fun i => products (Low.of_signs (T.locus i) (Fits.start le_rfl))
    (Fits.start (T.small.size i)))

def Compatible (U : Set (RealSpace a)) := ∀ t ∈ U, t ∈ T.valid →
  U ⊆ T.valid ∧ T.Products U ∧ ∃ h : B.Joint (Subtype.val : U → _), (B.pull _ h).Cancel

theorem partition : Refine N 106 T.Compatible := by
  have hv := (Refine.predicate (Low.of_signs T.guard (Fits.start le_rfl))).widen (by decide : 0 ≤ 104)
  have hp := (T.node_products.widen (by decide : 101 ≤ 104)).both hv
  have hj := T.joint.both (T.patterns.widen (by decide : 13 ≤ 104))
  refine (hp.both hj).mp fun U _ he t ht ht' => ?_
  obtain ⟨⟨hr,hs⟩,hd,hq⟩ := he
  have hu : U ⊆ T.valid := fun x hx => (hs t ht x hx).mp ht'
  exact ⟨hu,hr,hd hu,B.cancel_of_fiber _ t (T.cancel _ ht') (fun u => hq hu _ ht _ u.2)⟩

end SharpPeriods.Diagram.Geometry