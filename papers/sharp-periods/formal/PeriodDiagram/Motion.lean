module

public import PeriodDiagram.Charge

@[expose] public section

/-!
# Quantitative transport in all columns

The same elementary budget accommodates the
homotopies, their faces and arrow images.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Volumes SharpPeriods.Boxes MeasureTheory
open Chains

namespace SharpPeriods.Diagram

variable {G : Shape} {a k n N d l : ℕ} {B : Bundle G (RealSpace a)} {U : Set (RealSpace a)}

structure Coordinates.Small (F : Coordinates B) (k N : ℕ) : Prop where
  size : ∀ i, a + F.dim i ≤ N
  slots : a ≤ N
  degree : k ≤ N
  nodes : G.count ≤ N
  arrows : ∀ i j, G.edges i j ≤ N

structure Room (k N d : ℕ) : Prop where
  size : N+4 ≤ d
  exponent : 10^(8*(N+1)) ≤ d
  prism : Prism.price k ≤ d

theorem Room.pow (h : Room k N d) {m : ℕ} (hm : m ≤ 8*(N+1)) : 10^m ≤ d :=
  (Nat.pow_le_pow_right (by decide) hm).trans h.exponent

theorem Room.fact (h : Room k N d) : Fact (4 ≤ d) := ⟨(Nat.le_add_left ..).trans h.size⟩

theorem Room.widen (h : Room k N d) {d' : ℕ} (he : d ≤ d') : Room k N d' :=
  ⟨h.size.trans he,h.exponent.trans he,h.prism.trans he⟩

namespace Coordinates

variable {F : Coordinates B} (h : B.Joint (Subtype.val : U → _))
  (H : B.homs (p := (Subtype.val : U → RealSpace a)))
  (hf : F.Small k N) (hd : Room k N d) (hA : F.Maps U d)
  (hU : Signs U d) (hH : ∀ i, Graph d 0 (F.atTime U i) (F.homotopy H i))

attribute [local irreducible] price

include hf hd hA hU hH in
theorem motion_step (hn : n ≤ k) :
    System.Description.Step (B.motion h H) (F.family h) k n (price d l) (price d (l+17)) := by
  let _ := hd.fact
  have hk := hf.degree
  have hs := hd.size
  have hn' : n+2 ≤ d := by omega
  have hP := F.prism_charge h H hU (l := l) hn' hH (fun i => hd.pow (by have := hf.size i; omega))
  have he := hA.motion hU h (l := l+8) (n := n+1)
    (fun i j => hd.pow (by have := hf.size i; have := hf.size j; omega))
  have hT := F.face_charge h hU (l := l+8) (n := n) (by omega)
  let b := price d (l+8)
  let s := price d (l+14)
  refine ⟨price d (l+7),b,N,s,hf.arrows,hP,?_,?_,he,?_⟩
  · have hw := price.mul (le_refl (price d l)) (hd.prism.trans (price.start l))
    exact price.add le_rfl (hw.trans (price.mono (by omega : l+1 ≤ l+7)))
  · exact fun i σ hσ j => (F.family h).mono _ _ (price.mono (by omega : l+8+2 ≤ l+14)) (hT _ _ hσ _)
  · have hN : N ≤ d := by omega
    have hv : b*(n+2) ≤ s := (price.mul le_rfl (hn'.trans (price.start (l+8)))).trans
      (price.mono (by omega : l+9 ≤ l+14))
    have hc := price.mul (hN.trans (price.start (l+8))) (le_refl b)
    have ha := price.mul ((hf.nodes.trans hN).trans (price.start (l+9))) hc
    have hb := price.add (price.add le_rfl hv) (ha.trans (price.mono (by omega : l+10 ≤ l+15)))
    exact price.add (price.mono (by omega : l ≤ l+16)) hb

def motionCost (d k : ℕ) := price d (3+17*(k+1))

include hf hd hA hU hH in
theorem motion_cost (u : U) {x : (B.fiber u.val).Total} (hx : x ∈ (B.fiber u.val).grade k)
    (he : (F.node u.val).Fits x d) :
    (F.family h).Fits (B.move h H k x) (motionCost d k) := by
  let _ := hd.fact
  have hk := hf.degree
  have hs := hd.size
  apply System.Description.move_charge (B.motion h H) (F.family h) (u := fun n => price d (3+17*n))
  · intro n hn
    rw [show 3+17*(n+1) = (3+17*n)+17 by omega]
    exact motion_step h H hf hd hA hU hH hn
  · exact F.start_charge h hU (by omega) u hx he

end Coordinates

end SharpPeriods.Diagram