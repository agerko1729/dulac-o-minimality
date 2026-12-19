module

public import PeriodDiagram.Trace
public import PeriodCycles.Fiber
public import PeriodDiagram.Specialize
public import PeriodTriangulation.Input

@[expose] public section

/-!
# Graph manipulations and affine precomposition

The correspondence notation agrees with the sign
budgets on restricted graphs in the integral estimates.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Volumes SharpPeriods.Boxes MeasureTheory

namespace SharpPeriods.Diagram

variable {X Y : Type} {n m p d j : ℕ} {a : X → RealSpace n} {b : X → RealSpace m}

theorem trace_set (S : Set (RealSpace n)) (ha : range a = S)
    (f : RealSpace n → RealSpace m) (he : ∀ x, b x = f (a x)) :
    {z : RealSpace (n+m) | Trace a b (initial z) (suffix z)} = mapGraph S f := by
  ext z
  constructor
  · rintro ⟨x,hx,hy⟩
    exact ⟨ha ▸ (show initial z ∈ range a from ⟨x,hx⟩),hy.symm.trans ((he x).trans (congrArg f hx))⟩
  · intro h
    obtain ⟨x,hx⟩ := ha.symm ▸ h.1
    exact ⟨x,hx,(he x).trans ((congrArg f hx).trans h.2.symm)⟩

theorem range_cross (u : X → RealSpace n) (v : Y → RealSpace m) :
    range (cross u v) = box (range u) (range v) := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,h⟩
    obtain ⟨hs,ht⟩ := join_iff.mp h
    exact ⟨⟨x,hs⟩,y,ht⟩
  · rintro ⟨⟨x,hx⟩,y,hy⟩
    exact ⟨(x,y),join_iff.mpr ⟨hx,hy⟩⟩

theorem range_sub {n : ℕ} (U : Set (RealSpace n)) : range (Subtype.val : U → RealSpace n) = U := by
  ext
  simp

theorem affine_const (c : RealSpace n) : PolyMap (fun _ : RealSpace p => c) 1 :=
  Tests.of_rep (fun i => Rep.const (c i) 1)

namespace Graph

theorem congr {a' : X → RealSpace n} {b' : X → RealSpace m} (h : Graph d j a b)
    (ha : ∀ x, a x = a' x) (hb : ∀ x, b x = b' x) : Graph d j a' b' := by
  rwa [← funext ha,← funext hb]

theorem flatten : Graph (price d j) 0 a b ↔ Graph d j a b := by simp only [Graph,Test,price.zero]

theorem bound {k : ℕ} (h : Graph d 0 a b) (he : d ≤ k) : Graph k 0 a b :=
  Signs.mono h (by simpa only [price.zero] using he)

theorem signs (h : Graph d j a b) {S : Set (RealSpace n)} (ha : range a = S)
    {f : RealSpace n → RealSpace m} (he : ∀ x, b x = f (a x)) : Signs (mapGraph S f) (price d j) := by
  rw [← trace_set S ha f he]
  exact h

theorem of_signs {S : Set (RealSpace n)} {f : RealSpace n → RealSpace m}
    (h : Signs (mapGraph S f) d) (ha : range a = S) (he : ∀ x, b x = f (a x)) : Graph d 0 a b := by
  rw [← trace_set S ha f he] at h
  exact Test.of_signs h

variable [Fact (4 ≤ d)]

theorem domain (h : Graph d j a b) (hd : 10^(n+m) ≤ d) :
    Test d (j+3) (· ∈ range a) := by
  refine (Test.ex h hd).iff fun z => ?_
  simp only [initial_append,suffix_append]
  exact ⟨fun ⟨_,x,hx,_⟩ => ⟨x,hx⟩,fun ⟨x,hx⟩ => ⟨b x,x,hx,rfl⟩⟩

theorem quadratic (h : Test d j (· ∈ range a)) {f : RealSpace n → RealSpace m}
    (hf : ∀ i, Rep (fun x => f x i) 2) (he : ∀ x, f (a x) = b x) : Graph d (j+1) a b := by
  have hk (i : Fin m) : Rep (fun z : RealSpace (n+m) => f (initial z) i) 2 :=
    Polynomial.substitute ((Copy.left n m).poly le_rfl) (hf i)
  have ht := (h.copy (Copy.left n m)).both (Test.poly_eq hk
    (fun i => (Rep.coordinate (Copy.right n m) i).mono (by decide : 1 ≤ 2)))
  refine ht.iff fun z => ?_
  exact ⟨fun ⟨⟨x,hx⟩,hv⟩ => ⟨x,hx,(he x).symm.trans ((congrArg f hx).trans hv)⟩,
    fun ⟨x,hx,hv⟩ => ⟨⟨x,hx⟩,(congrArg f hx).symm.trans ((he x).trans hv)⟩⟩

theorem pre {t : Y → RealSpace p} {s : Y → RealSpace m} {f : X → Y} {r : RealSpace n → RealSpace p}
    (h : Graph d j t s) (g : Test d j (· ∈ range a)) (hr : PolyMap r 1)
    (he : ∀ x, t (f x) = r (a x)) (hi : Function.Injective t) :
    Graph d (j+1) a (s ∘ f) := by
  have hk : PolyMap (fun z : RealSpace (n+m) => r (initial z)) 1 := by
    obtain ⟨q,hq,hv⟩ := hr
    exact Tests.of_rep (fun i => Polynomial.substitute ((Copy.left n m).poly le_rfl)
      (show Rep (fun x => r x i) 1 from ⟨q i,hq i,fun x => hv x i⟩))
  refine ((g.copy (Copy.left n m)).both (h.affine hk ((Copy.right n m).poly le_rfl))).iff fun z => ?_
  constructor
  · rintro ⟨⟨x,hx⟩,y,hy,hv⟩
    exact ⟨x,hx,(congrArg s (hi ((he x).trans ((congrArg r hx).trans hy.symm)))).trans hv⟩
  · rintro ⟨x,hx,hv⟩
    exact ⟨⟨x,hx⟩,f x,(he x).trans (congrArg r hx),hv⟩

end Graph

end SharpPeriods.Diagram

end

/-!
## Embedding the nodes of a finite diagram

Graphs of arrows use the parameter once, followed
by source and target coordinates. No smoothness of
the fibers is needed to compare total homology.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Volumes SharpPeriods.Boxes MeasureTheory
open Chains

namespace SharpPeriods.Diagram

def tail {n : ℕ} (x : Delta n) : RealSpace n := (exit x).val

theorem tail_enter {n : ℕ} (x : simplex n) : tail (enter x) = x.val := congrArg Subtype.val ((chart n).left_inv x)

theorem tail_inv {n : ℕ} (x : Delta n) : asDelta (tail x) = x := by
  rw [asDelta_mem (show tail x ∈ simplex n from (exit x).2)]
  exact (chart n).right_inv x

theorem tail_inj {n : ℕ} : Function.Injective (tail (n := n)) := Function.LeftInverse.injective tail_inv

theorem range_tail (n : ℕ) : range (tail (n := n)) = simplex n :=
  Subset.antisymm (fun _ ⟨x,h⟩ => h ▸ (exit x).2) (fun y hy => ⟨enter ⟨y,hy⟩,tail_enter _⟩)

theorem sample_iff {n m d : ℕ} (σ : Simp (RealSpace m) n) :
    Graph d 0 tail σ ↔ Signs (mapGraph (simplex n) (sample σ)) d := by
  have he : ∀ x, σ x = sample σ (tail x) := fun x => (congrArg σ (tail_inv x)).symm
  simp only [Graph,Test,trace_set _ (range_tail n) _ he,price.zero]

variable {G : Shape} {a : ℕ} (B : Bundle G (RealSpace a))

structure Coordinates where
  dim : G.Node → ℕ
  frame : ∀ i, Triangulating.Frame (B.X i) (dim i)

namespace Coordinates

variable {B} (F : Coordinates B) (U : Set (RealSpace a))

abbrev place (t : RealSpace a) (i : G.Node) : C((B.fiber t).X i,RealSpace (F.dim i)) :=
  (F.frame i).fiber (B.node i) t

theorem place_inj (t) (i) : Function.Injective (F.place t i) :=
  (F.frame i).embedding.injective.comp Subtype.val_injective

abbrev Space (i : G.Node) := B.space (Subtype.val : U → _) i

def spot (i : G.Node) (x : Space (B := B) U i) := Fin.append x.val.1.val ((F.frame i).map x.val.2)

theorem spot_inj (i : G.Node) : Function.Injective (F.spot U i) := by
  intro x y he
  exact Subtype.ext (cross_inj Subtype.val_injective (F.frame i).embedding.injective he)

variable {U}

def arrows (i j : G.Node) (e : G.Edge i j) : Set (RealSpace (a+(F.dim j+F.dim i))) :=
  {z | Trace (F.place (initial z) j) ((F.place (initial z) i) ∘ B.map i j e (initial z))
    (initial (suffix z)) (suffix (suffix z))}

def node (t : RealSpace a) : (B.fiber t).Description where
  item _ i d := {σ | Graph d 0 tail ((F.place t i).comp σ)}
  mono _ _ _ _ h _ hx := Graph.bound hx h

variable (h : B.Joint (Subtype.val : U → _))

def domain (U : Set (RealSpace a)) (n : ℕ) : U × Delta n → RealSpace (a+n) := cross Subtype.val tail

theorem domain_inj (U : Set (RealSpace a)) (n : ℕ) : Function.Injective (domain U n) :=
  cross_inj Subtype.val_injective tail_inj

theorem domain_eq (U : Set (RealSpace a)) (n : ℕ) : range (domain U n) = box U (simplex n) := by
  rw [domain,range_cross,range_sub,range_tail]

def record {n : ℕ} {i : G.Node} (σ : Simp ((B.families h).X i) n) (x : U × Delta n) :=
  F.spot U i (σ x.2 x.1)

def family : (B.families h).Description where
  item n _ d := {σ | Graph d 0 (domain U n) (F.record h σ)}
  mono _ _ _ _ he _ hx := Graph.bound hx he

def time (t : unitInterval) : RealSpace 1 := fun _ => t.val

theorem time_inj : Function.Injective time := fun _ _ he => Subtype.ext (congrFun he 0)

def atTime (U : Set (RealSpace a)) (i : G.Node) :=
  cross (cross (Subtype.val : U → RealSpace a) time) (F.spot U i)

theorem atTime_inj (i : G.Node) : Function.Injective (F.atTime U i) :=
  cross_inj (cross_inj Subtype.val_injective time_inj) (F.spot_inj U i)

def homotopy (H : B.homs (p := (Subtype.val : U → RealSpace a))) (i : G.Node)
    (x : (U × unitInterval) × Space (B := B) U i) := F.spot U i ((H x.1.1 i).hom (x.1.2,x.2))

end Coordinates

end SharpPeriods.Diagram