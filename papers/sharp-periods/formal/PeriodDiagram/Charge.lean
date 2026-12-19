module

public import PeriodDiagram.Input

@[expose] public section

/-!
# Costs of applying the diagram arrows

The supplied graphs need only be correct at valid
parameters. Over a parameter piece the corresponding
map of total spaces also preserves the first block
of coordinates.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Volumes SharpPeriods.Boxes MeasureTheory
open Chains

namespace SharpPeriods.Diagram.Coordinates

variable {G : Shape} {a N d l : ℕ} {B : Bundle G (RealSpace a)} (F : Coordinates B)
    {V U : Set (RealSpace a)}

def Maps (V : Set (RealSpace a)) (N : ℕ) := ∀ i j (e : G.Edge i j),
  ∃ S : Set (RealSpace (a+(F.dim j+F.dim i))), Signs S N ∧
    ∀ t ∈ V, ∀ z, Fin.append t z ∈ S ↔ Fin.append t z ∈ F.arrows i j e

variable {F} {i j : G.Node} (e : G.Edge i j)

theorem arrow_iff (t : RealSpace a) (z : RealSpace (F.dim j+F.dim i)) :
    Fin.append t z ∈ F.arrows i j e ↔
    Trace (F.place t j) ((F.place t i) ∘ B.map i j e t) (initial z) (suffix z) := by
  change Trace (F.place (initial (Fin.append t z)) j) _ _ _ ↔ _
  rw [initial_append,suffix_append]

theorem Maps.restrict (h : F.Maps V N) (hU : U ⊆ V) (hN : N ≤ d) : F.Maps U d := by
  intro r s f
  obtain ⟨A,hA,ha⟩ := h r s f
  exact ⟨A,hA.mono hN,fun t ht => ha t (hU ht)⟩

theorem Maps.fiber (h : F.Maps V d) {t : RealSpace a} (ht : t ∈ V) :
    Graph d 0 (F.place t j) ((F.place t i) ∘ B.map i j e t) := by
  obtain ⟨S,hs,he⟩ := h i j e
  have hh := (Test.of_signs hs).affine ((affine_const t).append ((Copy.refl _).poly le_rfl))
  exact hh.iff (fun z => (he t ht z).trans (arrow_iff e t z))

theorem arrow_spot (x : RealSpace (a+F.dim j)) (y : RealSpace (a+F.dim i)) :
    Trace (F.spot U j) ((F.spot U i) ∘ B.arrow (Subtype.val : U → _) i j e) x y ↔
      initial x ∈ U ∧ initial x = initial y ∧
      Fin.append (initial x) (Fin.append (suffix x) (suffix y)) ∈ F.arrows i j e := by
  constructor
  · rintro ⟨⟨⟨u,v⟩,hv⟩,rfl,rfl⟩
    simp only [spot,Function.comp_apply,Bundle.arrow,initial_append,suffix_append]
    rw [arrow_iff,initial_append,suffix_append]
    exact ⟨u.property,True.intro,⟨v,hv⟩,rfl,rfl⟩
  · rw [arrow_iff,initial_append,suffix_append]
    rintro ⟨hu,he,v,hx,hy⟩
    exact ⟨⟨(⟨_,hu⟩,v.val),v.2⟩,join_iff.mpr ⟨rfl,hx⟩,join_iff.mpr ⟨he,hy⟩⟩

variable [Fact (4 ≤ d)]

theorem Maps.total (h : F.Maps U d) (hU : Signs U d) :
    Graph d 2 (F.spot U j) ((F.spot U i) ∘ B.arrow (Subtype.val : U → _) i j e) := by
  obtain ⟨S,hs,he⟩ := h i j e
  have x := Copy.left (a+F.dim j) (a+F.dim i)
  have y := Copy.right (a+F.dim j) (a+F.dim i)
  have u := (Copy.left a (F.dim j)).comp x
  have v := (Copy.left a (F.dim i)).comp y
  have hx := (Copy.right a (F.dim j)).comp x
  have hy := (Copy.right a (F.dim i)).comp y
  have ht := (Test.eq u v).both ((Test.of_signs hs).copy (u.append (hx.append hy)))
  have hr := (((Test.of_signs hU).copy u).widen (by decide : 0 ≤ 1)).both ht
  refine hr.iff (fun z => ?_)
  rw [arrow_spot]
  exact and_congr_right (fun hz => and_congr_right (fun _ => he _ hz _))

theorem Maps.charge (h : F.Maps V d) {t : RealSpace a} (ht : t ∈ V) {n : ℕ}
    (hd : ∀ i j, 10^(n+F.dim i+F.dim j) ≤ d) :
    (F.node t).ArrowCharge n (price d l) (price d (l+4)) := by
  intro r s f σ hσ
  have hv := Graph.flatten.mp hσ
  have hw := (h.fiber f ht).widen (Nat.zero_le l)
  exact Graph.flatten.mpr (hv.post hw (f := σ) (fun _ => rfl) (F.place_inj _ _) (hd _ _))

theorem Maps.motion (h : F.Maps U d) (hU : Signs U d) (hc : B.Joint (Subtype.val : U → _))
    {n : ℕ} (hd : ∀ i j, 10^(a+n+(a+F.dim i)+(a+F.dim j)) ≤ d) :
    (F.family hc).ArrowCharge n (price d l) (price d (l+6)) := by
  intro r s f σ hσ
  have hv := (Graph.flatten.mp hσ).widen (by omega : l ≤ l+2)
  have hw := (h.total f hU).widen (by omega : 2 ≤ l+2)
  exact Graph.flatten.mpr
    (hv.post hw (f := fun x : U × Delta n => σ x.2 x.1) (fun _ => rfl) (F.spot_inj _ _) (hd _ _))

end SharpPeriods.Diagram.Coordinates

end

/-!
## Costs of affine simplex and prism maps

Each affine barycentric coordinate has a linear
polynomial extension in independent coordinates.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Volumes SharpPeriods.Boxes MeasureTheory
open Chains

namespace SharpPeriods.Diagram

variable {n m p a d l : ℕ} {U : Set (RealSpace a)}

theorem affine_subst {g : RealSpace n → RealSpace m} {f : RealSpace m → RealSpace p}
    (hf : PolyMap f 1) (hg : PolyMap g 1) : PolyMap (f ∘ g) 1 := by
  obtain ⟨q,hq,he⟩ := hf
  exact Tests.of_rep (fun i => Polynomial.substitute hg (show Rep (fun z => f z i) 1 from ⟨q i,hq i,fun x => he x i⟩))

theorem Prism.Linear.extension {f : Delta n → ℝ} (h : Linear f) :
    ∃ r : RealSpace n → ℝ, Rep r 1 ∧ ∀ x, f x = r (tail x) := by
  obtain ⟨v,hv⟩ := h
  let g := fun x : RealSpace n => ∑ i, v i * bary x i
  refine ⟨g,Rep.sum (fun i => Tests.scale (Polynomial.bary_rep i) (v i)),fun x => ?_⟩
  have he : ∀ i, x.weights i = bary (tail x) i := fun i => by
    have hh := enter_weights (exit x) i
    rw [show enter (exit x) = x from (chart n).right_inv x] at hh
    exact hh
  simp only [hv,affine_apply,g,he,smul_eq_mul,mul_comm]

theorem Prism.extensions {f : Delta n → RealSpace m} (hf : ∀ i, Linear (fun z => f z i)) :
    ∃ r : RealSpace n → RealSpace m, PolyMap r 1 ∧ ∀ x, f x = r (tail x) := by
  choose g hg he using (fun i => (hf i).extension)
  exact ⟨fun z i => g i z,Tests.of_rep hg,fun x => funext (fun i => he i x)⟩

theorem Graph.linear {X : Type} {f : X → RealSpace n} {g : X → RealSpace m} {r : RealSpace n → RealSpace m}
    [Fact (4 ≤ d)] (h : Test d l (· ∈ range f)) (hr : PolyMap r 1) (he : ∀ x, g x = r (f x)) :
    Graph d (l+1) f g := by
  obtain ⟨q,hq,hv⟩ := hr
  exact Graph.quadratic h (fun i => ⟨q i,(hq i).trans (by decide),fun x => hv x i⟩) (fun x => (he x).symm)

namespace Coordinates

theorem domain_linear {f : Delta n → RealSpace m} (hf : ∀ i, Prism.Linear (fun z => f z i)) :
    ∃ r : RealSpace (a+n) → RealSpace (a+m), PolyMap r 1 ∧
      ∀ x : U × Delta n, Fin.append x.1.val (f x.2) = r (domain U n x) := by
  obtain ⟨s,hs,he⟩ := Prism.extensions hf
  have hh := ((Copy.left a n).poly le_rfl).append (affine_subst hs ((Copy.right a n).poly le_rfl))
  exact ⟨_,hh,fun x => by simp only [domain,cross,initial_append,Function.comp_apply,suffix_append,he]⟩

variable [Fact (4 ≤ d)]

theorem domain_test (hU : Signs U d) (hn : n+1 ≤ d) :
    Test d 1 (· ∈ range (domain U n)) := by
  rw [domain_eq]
  exact ((Test.of_signs hU).copy (Copy.left a n)).both
    ((Test.of_signs ((Polynomial.simplex_signs n).mono hn)).copy (Copy.right a n))

variable {G : Shape} {B : Bundle G (RealSpace a)} (F : Coordinates B) (h : B.Joint (Subtype.val : U → _))
    (hU : Signs U d) {i : G.Node}

include hU in
theorem start_atom (hn : n+1 ≤ d) (u : U) (σ : Simp ((B.fiber u.val).X i) n)
    (hσ : σ ∈ (F.node u.val).item n i d) :
    ((B.start h u).map i).comp σ ∈ (F.family h).item n i (price d 3) := by
  have ha := domain_test hU hn
  have hv := (show Graph d 0 tail ((F.place u.val i).comp σ) from hσ).widen (by decide : 0 ≤ 1)
  have ht := hv.pre ha ((Copy.right a n).poly le_rfl) (f := Prod.snd)
    (fun _ => (suffix_append ..).symm) tail_inj
  have hg := Graph.linear ha (affine_const u.val) (g := fun _ => u.val) (fun _ => rfl)
  exact Graph.flatten.mpr (hg.fork ht (domain_inj _ _))

include hU in
theorem start_charge {k : ℕ} (hk : k+1 ≤ d) (u : U) {x : (B.fiber u.val).Total}
    (hx : x ∈ (B.fiber u.val).grade k) (he : (F.node u.val).Fits x d) :
    (F.family h).Fits ((B.start h u).lift x) (price d 3) := by
  intro n i
  by_cases hn : n ≤ k
  · exact ((he n i).push _ (F.start_atom h hU (by omega) u)).widen (price.start _)
  · rw [(B.start h u).grade hx n i (by omega)]
    exact System.Description.Charged.zero

end Coordinates

end SharpPeriods.Diagram

end

/-!
## Charging a column of diagram transport

The semialgebraic graph of each node homotopy includes
the desired parameter, time, and the old and new total
space points.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Volumes SharpPeriods.Boxes MeasureTheory
open Chains

namespace SharpPeriods.Diagram.Coordinates

variable {G : Shape} {n m a d l : ℕ} [Fact (4 ≤ d)] {B : Bundle G (RealSpace a)}
  {U : Set (RealSpace a)} (F : Coordinates B) (h : B.Joint (Subtype.val : U → _))
  (H : B.homs (p := (Subtype.val : U → RealSpace a))) (hU : Signs U d) {i : G.Node}

include hU in
theorem linear_charge (hn : n+1 ≤ d) (τ : Delta n → Delta m)
    (ht : ∀ j, Prism.Linear (fun z => (τ z).weights j))
    (σ : Simp ((B.families h).X i) m) (hσ : σ ∈ (F.family h).item m i (price d l)) :
    Graph d (l+2) (domain U n) (fun z : U × Delta n => F.record h σ (z.1,τ z.2)) := by
  obtain ⟨r,hr,he⟩ := domain_linear (U := U) (f := tail ∘ τ) (fun j => ht j.succ)
  have ha := (domain_test hU hn).widen (by omega : 1 ≤ l+1)
  have hv := (Graph.flatten.mp hσ).widen (Nat.le_succ l)
  exact hv.pre ha hr (f := fun z : U × Delta n => (z.1,τ z.2)) he (domain_inj _ _)

include hU in
theorem face_charge (hn : n+1 ≤ d) : (F.family h).FaceCharge n (price d l) (price d (l+2)) := by
  intro r σ hσ j
  have ht := Prism.Flat.side (Prism.Flat.endMap n 0) j
  exact Graph.flatten.mpr (F.linear_charge h hU hn (front j) ht.space σ hσ)

include hU in
theorem prism_charge (hn : n+2 ≤ d) (hH : ∀ i, Graph d 0 (F.atTime U i) (F.homotopy H i))
    (hd : ∀ i, 10^(a+(n+1)+(a+F.dim i)+((a+1)+(a+F.dim i))) ≤ d) :
    System.Description.PrismCharge (B.motion h H) (F.family h) n (price d l) (price d (l+7)) := by
  intro r σ hσ τ hτ
  let u := fun z : U × Delta (n+1) => ((z.1,(τ z.2).1),σ (τ z.2).2 z.1)
  have hs := F.linear_charge h hU hn (fun x => (τ x).2) hτ.space σ hσ
  obtain ⟨v,hv,he⟩ := domain_linear (U := U) (f := fun z => time (τ z).1) (fun _ => hτ.time)
  have ha := (domain_test hU hn).widen (by omega : 1 ≤ l+1)
  have ht := Graph.linear ha hv he
  have hg := ht.fork hs (domain_inj _ _)
  have hh := (hH r).widen (by omega : 0 ≤ l+3)
  exact Graph.flatten.mpr (hg.post hh (f := u) (fun _ => rfl) (F.atTime_inj r) (hd r))

end SharpPeriods.Diagram.Coordinates