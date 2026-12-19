module

public import PeriodDiagram.Image
public import PeriodDiagram.PrismCount
public import PeriodDiagram.Normalize
public import PeriodDiagram.PrismSeed

@[expose] public section

/-!
# Total homology over the complex numbers

A homology class is a homogeneous total cycle modulo
the submodule of boundaries. The morphism on classes
agrees with applying the node maps to any representative.
-/

noncomputable section

set_option autoImplicit false

namespace SharpPeriods.Diagram.System

variable {G : Shape} (D : System G) (k : ℕ)

def equivCycle : Setoid (D.cycles k) where
  r x y := D.same k x.val y.val
  iseqv := ⟨fun x => D.same_refl k x,fun h => h.symm,fun h g => h.trans g⟩

def H := Quotient (D.equivCycle k)

def project : D.cycles k → D.H k := Quotient.mk _

theorem project_surjective : Function.Surjective (D.project k) := Quotient.mk_surjective

theorem class_eq {x y : D.cycles k} : D.project k x = D.project k y ↔ D.same k x y := Quotient.eq

namespace Morphism

variable {D} {E : System G} (f : D.Morphism E) (k : ℕ)

def cycles (x : D.cycles k) : E.cycles k := ⟨f.lift x.val,f.cycle x.property⟩

def classes : D.H k → E.H k := Quotient.map (f.cycles k) (fun _ _ h => f.same h)

theorem on_class (x : D.cycles k) : f.classes k (D.project k x) = E.project k (f.cycles k x) := rfl

theorem surj (h : f.Onto k) : Function.Surjective (f.classes k) := by
  intro v
  obtain ⟨z,rfl⟩ := E.project_surjective k v
  obtain ⟨x,hx,he⟩ := h _ z.2
  exact ⟨D.project k ⟨x,hx⟩,(E.class_eq k).mpr he.symm⟩

theorem inj (h : f.Faithful k) : Function.Injective (f.classes k) := by
  intro x y he
  obtain ⟨u,rfl⟩ := D.project_surjective k x
  obtain ⟨v,rfl⟩ := D.project_surjective k y
  rw [on_class,on_class,E.class_eq] at he
  exact (D.class_eq k).mpr (h _ _ he)

theorem iso (hc : E.Cancel) (hi : f.Injective) (S : f.image.Shift) : Function.Bijective (f.classes k) :=
  ⟨f.inj k (f.faithful hc hi S k),f.surj k (f.onto hc hi S k)⟩

theorem classes_comp {F : System G} (g : E.Morphism F) (x : D.H k) :
    (g.comp f).classes k x = g.classes k (f.classes k x) := by
  obtain ⟨y,rfl⟩ := D.project_surjective k x
  simp only [on_class]
  exact congrArg (F.project k) (Subtype.ext (f.lift_comp g y.val))

end Morphism

end SharpPeriods.Diagram.System

end

/-!
## Node retractions suffice to move a diagram

The homotopies may fail to commute with the arrows.
They only need to preserve the image of the desired
subdiagram. The signed corrections account for the
failure of commutation.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

local notation "I" => unitInterval

namespace SharpPeriods.Diagram

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem embedded_range (f : C(X,Y)) (h : Topology.IsEmbedding f) (n : ℕ) :
    (mapping f n).range = supports (within (range f) n) := by
  rw [mapping,push_range]
  congr 1
  ext σ
  constructor
  · rintro ⟨τ,rfl⟩ x
    exact mem_range_self _
  · intro he
    choose τ hτ using he
    have hc : Continuous τ := h.continuous_iff.mpr (by rw [show f ∘ τ = σ from funext hτ]; exact σ.continuous)
    exact ⟨⟨τ,hc⟩,ContinuousMap.ext hτ⟩

structure Retraction (A : Set X) where
  hom : C(I × X,X)
  start : ∀ x, hom (0,x) ∈ A
  finish : ∀ x, hom (1,x) = x
  stay : ∀ t x, x ∈ A → hom (t,x) ∈ A

namespace Retraction

variable {A : Set X} (H : Retraction A) {n : ℕ}

theorem preserves {z : Chain X n} (hz : z ∈ supports (within A n)) :
    Prism.prism H.hom n z ∈ supports (within A (n+1)) := by
  refine apply_supported _ (fun σ hσ => ?_) hz
  rw [Prism.prism,Prism.carry_atom]
  exact mapping_within (H.hom.comp (Prism.tower σ)) (fun y => H.stay _ _ (hσ y.2)) _

theorem projects (z : Chain X n) (hz : Prism.side H.hom n z ∈ supports (within A n)) :
    z - boundary X n (Prism.prism H.hom n z) ∈ supports (within A n) := by
  have he : H.hom.comp (Prism.endMap X 1) = ContinuousMap.id X := ContinuousMap.ext H.finish
  rw [Prism.differential,he,mapping_id,sub_sub,sub_sub_cancel]
  exact (supports _).add_mem (mapping_within _ H.start z) hz

end Retraction

namespace System

variable {G : Shape} (D : System G) {E : System G}

structure Retracts (S : D.Supported) where
  locus : ∀ i, Set (D.X i)
  supported : ∀ n i, S.node n i = supports (within (locus i) n)
  hom : ∀ i, Retraction (locus i)

variable {D}

def Retracts.shift {S : D.Supported} (H : D.Retracts S) : S.Shift where
  op n i := Prism.prism (H.hom i).hom n
  zero _ _ := map_zero _
  shifts n i z hz := by
    rw [H.supported]
    apply (H.hom i).projects
    cases n with
    | zero => rw [Prism.side_zero]; exact (supports _).zero_mem
    | succ n =>
      change boundary _ n z ∈ S.node n i at hz
      rw [H.supported] at hz
      rw [Prism.side_succ]
      exact (H.hom i).preserves hz

variable (f : D.Morphism E)

def Morphism.retracts (hi : ∀ i, Topology.IsEmbedding (f.map i))
    (H : ∀ i, Retraction (range (f.map i))) : E.Retracts f.image where
  locus i := range (f.map i)
  supported n i := embedded_range (f.map i) (hi i) n
  hom := H

end System

end SharpPeriods.Diagram

end

/-!
## Measuring a total chain

At each node the same integer bounds the number of
terms and the complexity of each simplex map. Sums
and pushes can be charged before collecting identical
generators.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram.System

variable {G : Shape} (D : System G)

structure Description where
  item : ∀ n i, ℕ → Set (Simp (D.X i) n)
  mono : ∀ n i, Monotone (item n i)

namespace Description

variable {D} (R : D.Description)

def Charged (d : ℕ) : D.Rules := fun n i x => Limited (R.item n i d) d x

def Fits (z : D.Total) (d : ℕ) : Prop := ∀ n i, R.Charged d n i (z n i)

variable {R} {n a b c : ℕ} {i : G.Node} {x y : Chain (D.X i) n}

theorem Charged.zero : R.Charged a n i 0 := Limited.zero

theorem Charged.widen (h : R.Charged a n i x) (hd : a ≤ b) : R.Charged b n i x :=
  h.larger (R.mono _ _ hd) hd

theorem Charged.scale (h : R.Charged a n i x) (w : ℂ) : R.Charged a n i (w • x) :=
  Limited.smul h w

theorem Charged.add (h : R.Charged a n i x) (g : R.Charged b n i y) : R.Charged (a+b) n i (x+y) :=
  Limited.add (h.larger (R.mono _ _ (Nat.le_add_right ..)) le_rfl)
    (g.larger (R.mono _ _ (Nat.le_add_left ..)) le_rfl)

theorem Charged.sub (h : R.Charged a n i x) (g : R.Charged b n i y) : R.Charged (a+b) n i (x-y) :=
  Limited.sub (h.larger (R.mono _ _ (Nat.le_add_right ..)) le_rfl)
    (g.larger (R.mono _ _ (Nat.le_add_left ..)) le_rfl)

theorem Fits.widen {x : D.Total} (h : R.Fits x a) (hd : a ≤ b) : R.Fits x b :=
  fun n i => (h n i).widen hd

variable (R)

def ArrowCharge (n a b : ℕ) : Prop :=
  ∀ i j e σ, σ ∈ R.item n j a → (D.map i j e).comp σ ∈ R.item n i b

theorem horizontal {z : D.Layer n} (hz : ∀ i, R.Charged a n i (z i))
    (he : R.ArrowCharge n a b) (hc : ∀ i j, G.edges i j ≤ c) (i) :
    R.Charged (b+G.count*(c*a)) n i (D.horiz n z i) := by
  have ht : Limited (R.item n i b) (G.count*(c*a)) (D.horiz n z i) := by
    rw [horiz_apply]
    apply Limited.indexed
    intro j
    rw [edge_apply]
    apply Limited.widen _ (Nat.mul_le_mul_right a (hc i j))
    apply Limited.indexed
    intro e
    exact ((hz j).push _ (he i j e)).smul _
  exact ht.larger (R.mono _ _ (Nat.le_add_right ..)) (Nat.le_add_left ..)

def FaceCharge (n a b : ℕ) : Prop :=
  ∀ i σ, σ ∈ R.item (n+1) i a → ∀ j, face σ j ∈ R.item n i b

theorem boundary_charge {z : Chain (D.X i) (n+1)} (h : R.Charged a (n+1) i z)
    (hf : R.FaceCharge n a b) : R.Charged (b+a*(n+2)) n i (boundary _ n z) := by
  have ht : Limited (R.item n i b) (a*(n+2)) (boundary _ n z) := by
    apply Limited.apply h
    intro σ hσ
    rw [boundary_atom]
    simpa only [mul_one] using Limited.indexed (fun j => (Limited.atom (hf i σ hσ j)).smul (sign j))
  exact ht.larger (R.mono _ _ (Nat.le_add_right ..)) (Nat.le_add_left ..)

end Description

end SharpPeriods.Diagram.System

end

/-!
## Quantitative reduction to bounded total cycles

Only the filler of a known boundary has to be bounded.
The correction replacing an ordinary cycle by a finite
model does not enter the final list of simplices.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram.System.Description

variable {G : Shape} {D : System G} (R : D.Description)

def ClosedNode : (n : ℕ) → (i : G.Node) → Chain (D.X i) n → Prop
  | 0, _, _ => True
  | n+1, _, x => boundary _ n x = 0

def NodeCycles (k a : ℕ) : Prop :=
  ∀ n ≤ k, ∀ i x, ClosedNode (D := D) n i x →
    ∃ u, R.Charged a n i (x - boundary _ n u)

def Fillers (n a b : ℕ) : Prop :=
  ∀ i (x : Chain (D.X i) (n+1)), R.Charged a n i (boundary _ n x) →
    ∃ y, boundary _ n x = boundary _ n y ∧ R.Charged b (n+1) i y

def Plan (k a : ℕ) (u : ℕ → ℕ) : Prop :=
  a ≤ u 0 ∧ ∀ n < k, ∃ b c v, (∀ i j, G.edges i j ≤ c) ∧
    R.ArrowCharge n (u n) b ∧ R.Fillers n (b+G.count*(c*u n)) v ∧ a+v ≤ u (n+1)

theorem reduction {k a : ℕ} (u : ℕ → ℕ) (hb : R.NodeCycles k a) (hp : R.Plan k a u) :
    D.Reduction k (fun n => R.Charged (u n) n) := by
  intro n hn x hx he i
  cases n with
  | zero =>
    obtain ⟨y,hy⟩ := hb 0 hn i (x 0 i) trivial
    exact ⟨y,hy.widen hp.1⟩
  | succ n =>
    obtain ⟨b,c,v,hc,ha,hf,hu⟩ := hp.2 n (by omega)
    have ht := R.horizontal (he n (Nat.lt_succ_self _)) ha hc i
    have hg : R.Charged (b+G.count*(c*u n)) n i (boundary _ n (x (n+1) i)) := by
      rw [D.boundary_eq hx n i]
      exact ht.scale _
    obtain ⟨z,hz,hv⟩ := hf i _ hg
    have h' : ClosedNode (D := D) (n+1) i (x (n+1) i - z) := by
      change boundary _ n _ = 0
      rw [map_sub,hz,sub_self]
    obtain ⟨y,hy⟩ := hb _ hn _ _ h'
    refine ⟨y,?_⟩
    have hh := (hy.add hv).widen hu
    rw [sub_right_comm,sub_add_cancel] at hh
    exact hh

theorem normalized {k a b : ℕ} (h : D.Cancel) (u : ℕ → ℕ) (hb : R.NodeCycles k a)
    (hp : R.Plan k a u) (hu : ∀ n ≤ k, u n ≤ b) {x : D.Total} (hx : x ∈ D.cycles k) :
    ∃ y ∈ D.cycles k, D.same k x y ∧ R.Fits y b := by
  obtain ⟨y,hy,he,hd⟩ := D.normalize h (fun n i => Charged.zero (R := R) (a := u n) (n := n) (i := i))
    (R.reduction u hb hp) hx
  refine ⟨y,hy,he,fun n i => ?_⟩
  by_cases hn : n ≤ k
  · exact (hd n i).widen (hu n hn)
  · rw [hy.1 n i (by omega)]
    exact Charged.zero

end SharpPeriods.Diagram.System.Description

end

/-!
## Quantitative motion along node homotopies

A prism, its faces and its images under the diagram
arrows account for every simplex changed in a step.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram.System.Description

variable {G : Shape} {D : System G} {S : D.Supported} (H : D.Retracts S) (R : D.Description)

def PrismCharge (n a b : ℕ) : Prop :=
  ∀ i σ, σ ∈ R.item n i a → ∀ τ : Simp (Prism.Body n) (n+1), Prism.Flat τ →
    ((H.hom i).hom.comp (Prism.tower σ)).comp τ ∈ R.item (n+1) i b

theorem fill_charge {k n a b : ℕ} (hn : n ≤ k) (h : PrismCharge H R n a b)
    {z : D.Total} (hz : R.Fits z a) (i) :
    R.Charged (b+a*Prism.price k) (n+1) i (H.shift.fill n z i) := by
  have he := Prism.transport_count (H.hom i).hom hn (hz n i) (h i)
  exact he.larger (R.mono _ _ (Nat.le_add_right ..)) (Nat.le_add_left ..)

def Step (k n u v : ℕ) : Prop :=
  ∃ a b c d, (∀ i j, G.edges i j ≤ c) ∧ PrismCharge H R n u a ∧
    a+u*Prism.price k ≤ b ∧ R.FaceCharge n b d ∧ R.ArrowCharge (n+1) b d ∧
    u + (d+b*(n+2)+G.count*(c*b)) ≤ v

theorem shift_charge {k n u v : ℕ} (hn : n ≤ k) {z : D.Total} (hz : R.Fits z u)
    (h : Step H R k n u v) : R.Fits (D.repair n (H.shift.fill n z) z) v := by
  obtain ⟨a,b,c,d,hc,hP,hb,hf,ha,hd⟩ := h
  let y := H.shift.fill n z
  have hy i : R.Charged b (n+1) i (y i) := (fill_charge H R hn hP hz i).widen hb
  intro m i
  by_cases h₁ : m = n
  · subst m
    rw [repair_here]
    exact ((hz n i).sub (R.boundary_charge (hy i) hf)).widen (by omega)
  by_cases h₂ : m = n+1
  · subst m
    rw [repair_next,Pi.sub_apply]
    have he := R.horizontal (fun j => (hy j).scale (G.sign j)) ha hc i
    exact ((hz _ i).sub he).widen (by omega)
  rw [repair_else D _ _ _ h₁ h₂]
  exact (hz _ _).widen (by omega)

theorem move_charge {k : ℕ} {u : ℕ → ℕ} (h : ∀ n ≤ k, Step H R k n (u n) (u (n+1)))
    {z : D.Total} (hz : R.Fits z (u 0)) : R.Fits (H.shift.move z (k+1)) (u (k+1)) := by
  have hh (n : ℕ) (hn : n ≤ k+1) : R.Fits (H.shift.move z n) (u n) := by
    induction n with
    | zero => exact hz
    | succ n ih => exact shift_charge H R (by omega) (ih (by omega)) (h _ (by omega))
  exact hh _ le_rfl

end SharpPeriods.Diagram.System.Description