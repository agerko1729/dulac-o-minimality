module

/-
Copyright (C) 2026 by Alex Gerko.
Adapted from Hilbert16/Interior/PlaneCover.lean and PersistentCover.lean
at b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2 of
https://github.com/agerko1729/hilbert-16-uniform (0BSD).
-/

public import DulacOmin.EdgeTest
public import Hilbert16.Interior.PersistentCover

@[expose] public section

/-! # Carrying a jointly definable tangent test through the regular-cover induction -/

noncomputable section

open Set Function Filter Dulac Hilbert16 Hilbert16.Interior.Bridge
open Hilbert16.Geometry Hilbert16.RegularCover Hilbert16.GlobalGraph Hilbert16.Geometry.PlaneTests
open scoped Topology

namespace DulacOmin.Cuts

section

def Marked (V : Plane → Plane) (E A : Set Plane) (n : ℕ) :=
  ∃ S : Finset (Set Plane), S.card ≤ n ∧ (∀ s ∈ S, Edge V E s) ∧ ∀ x ∈ A, ∃ s ∈ S, x ∈ s

variable {V : Plane → Plane} {E A B : Set Plane} {n m : ℕ}

namespace Marked

theorem empty : Marked V E ∅ 0 := ⟨∅,by simp,by simp,by simp⟩

theorem mono (h : Marked V E A n) (h' : B ⊆ A) : Marked V E B n := by
  obtain ⟨S,hs,ht,h⟩ := h
  exact ⟨S,hs,ht,fun x hx => h x (h' hx)⟩

theorem union (h : Marked V E A n) (h' : Marked V E B m) : Marked V E (A ∪ B) (n+m) := by
  classical
  obtain ⟨S,hs,ht,h⟩ := h
  obtain ⟨T,hs',ht',h'⟩ := h'
  refine ⟨S ∪ T,(Finset.card_union_le ..).trans (Nat.add_le_add hs hs'),?_,?_⟩
  · intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact ht s hs
    exact ht' s hs
  rintro x (hx|hx)
  · obtain ⟨s,hs,he⟩ := h x hx
    exact ⟨s,Finset.mem_union_left _ hs,he⟩
  obtain ⟨s,hs,he⟩ := h' x hx
  exact ⟨s,Finset.mem_union_right _ hs,he⟩

theorem widen {E' : Set Plane} (h : Marked V E A n) (he : E ⊆ E') : Marked V E' A n := by
  obtain ⟨s, hs, hk, hc⟩ := h
  exact ⟨s, hs, fun i hi => Edge.mono (hk i hi) he, hc⟩

theorem enumerate (h : Marked V E A n) :
    ∃ f : Fin n → Set Plane, (∀ i, Edge V E (f i)) ∧ ∀ x ∈ A, ∃ i, x ∈ f i := by
  classical
  obtain ⟨S,hs,ht,h⟩ := h
  let j : S ↪ Fin n := (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb (by simpa using hs))
  let f := fun i => if h : ∃ s, j s = i then (Classical.choose h : ↥S).val else ∅
  have he (s : ↥S) : f (j s) = s.val := by
    have h' : ∃ w, j w = j s := ⟨s,rfl⟩
    unfold f
    rw [dite_eq_left h',j.injective (Classical.choose_spec h')]
  refine ⟨f, ?_, ?_⟩
  · intro i
    unfold f
    split_ifs with hi
    · exact ht _ (Classical.choose hi).property
    exact Edge.empty
  intro x hx
  obtain ⟨s, hs, h'⟩ := h x hx
  exact ⟨j ⟨s, hs⟩, by rw [he]; exact h'⟩

theorem components {X : Type} [TopologicalSpace X] {s : Set X} {u : X → Plane}
    (hn : ENat.card (ConnectedComponents X) ≤ n)
    (hk : ∀ x ∈ s, Edge V E (u '' connectedComponent x)) : Marked V E (u '' s) n := by
  classical
  let C := ConnectedComponents X
  have : Finite C := ENat.card_lt_top.mp (hn.trans_lt (ENat.natCast_lt_top n))
  let : Fintype C := Fintype.ofFinite _
  have hn' : Fintype.card C ≤ n := by
    rw [ENat.card_eq_coe_fintype_card] at hn
    exact_mod_cast hn
  choose x hx using (ConnectedComponents.surjective_coe : Surjective (ConnectedComponents.mk : X → C))
  let A := fun c => u '' connectedComponent (x c)
  let S := (Finset.univ.image A).filter (Edge V E)
  refine ⟨S,(Finset.card_filter_le ..).trans (Finset.card_image_le.trans hn'),
    fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  let c := ConnectedComponents.mk z
  have he : A c = u '' connectedComponent z := by
    unfold A
    rw [ConnectedComponents.coe_eq_coe.mp (hx c)]
  exact ⟨A c,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ c),he.symm ▸ hk z hz⟩,
    he.symm ▸ mem_image_of_mem _ mem_connectedComponent⟩

end Marked

end

variable {A α P X : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {T : Set Atom} {V : A × Plane → Plane} {pid : α → A}

/-- The number of edges and the list of tests do not depend on the field.
The label can be chosen separately at each field. -/
def Family (T : Set Atom) (pid : α → A) (V : A × Plane → Plane) (s : α → Set Plane) :=
  ∃ (n : ℕ) (D : Monotone.Tests T V), ∀ a, ∃ b,
    Marked (fun x => V (pid a, x)) (D.points (pid a) b) (s a) n

variable {s t : α → Set Plane}

theorem Family.empty : Family T pid V (fun _ => ∅) :=
  ⟨0, Monotone.Tests.singleton T V, fun _ => ⟨0, Marked.empty⟩⟩

theorem Family.mono (h : Family T pid V t) (hs : ∀ a, s a ⊆ t a) : Family T pid V s := by
  obtain ⟨n, D, h⟩ := h
  refine ⟨n, D, fun a => ?_⟩
  obtain ⟨b, hb⟩ := h a
  exact ⟨b, hb.mono (hs a)⟩

theorem Family.union (hs : Family T pid V s) (ht : Family T pid V t) :
    Family T pid V (fun a => s a ∪ t a) := by
  obtain ⟨n, D, hs⟩ := hs
  obtain ⟨m, E, ht⟩ := ht
  refine ⟨n + m, D.union E, fun a => ?_⟩
  obtain ⟨b, hb⟩ := hs a
  obtain ⟨c, hc⟩ := ht a
  refine ⟨(b,c), ?_⟩
  rw [Monotone.Tests.union_points]
  exact (hb.widen subset_union_left).union (hc.widen subset_union_right)

def cover (T : Set Atom) (pid : α → A) (V : A × Plane → Plane) (p : α → P)
    (u : P × X → Plane) : RegularCover.Cover P X where
  good s := Family T pid V (fun a => (fun x => u (p a,x)) '' s (p a))
  empty := by simpa only [image_empty] using (Family.empty (T := T) (pid := pid) (V := V))
  mono h ht := ht.mono (fun a => image_mono (h _))
  union hs ht := by simpa only [image_union] using hs.union ht

variable {Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem marked_regular {p : α → P} {u : P × X → Plane}
    (Q : Monotone.Tests T V) (q : α → Q.label.X)
    {D : Datum P X Y} (hn : D.ComponentBound) (hi : D.FullRank)
    {s : P → Set X} (hs : ∀ p x, x ∈ s p → (p,x) ∈ D.dom.U)
    {f : P × X → ℝ} (hf : AnalyticOnNhd ℝ f D.dom.U)
    (H : ∀ a T, Locus (slice D.f (p a)) T → T ⊆ D.fibre (p a) →
       (∀ x ∈ T, f (p a,x) = 0) → (T ∩ s (p a)).Nonempty → Edge (fun x => V (pid a,x)) (Q.points (pid a) (q a)) (slice u (p a) '' T)) :
    (cover T pid V p u).good (persistent s D.f f) := by
  obtain ⟨n,hn⟩ := hn
  refine ⟨n,Q,fun a => ⟨q a,?_⟩⟩
  let r := p a
  let U := (D.slice r).U
  let F := slice D.f r
  let S := persistent s D.f f r
  let Z := source U F
  let e := slice u r
  let B := {z : Z | z.val ∈ S}
  have he : e '' S ⊆ (e ∘ Subtype.val) '' B := by
    rintro y ⟨x,hx,rfl⟩
    exact ⟨⟨x,hs _ _ hx.1.1,hx.1.2.1⟩,hx,rfl⟩
  have hU : IsOpen U := (D.slice r).isOpen
  have hF : AnalyticOnNhd ℝ F U := D.analytic_eqn r
  have hg : AnalyticOnNhd ℝ (slice f r) U := fun x hx => (hf _ hx).comp (analyticAt_const.prod analyticAt_id)
  have hI : ∀ x ∈ Z, Surjective (fderiv ℝ F x) := by
    intro x hx
    exact jac_eq (D.analytic (r,x) hx.1) ▸ hi r x hx
  refine (Marked.components (X := Z) (hn r) ?_).mono he
  intro z hz
  have hz' : ∀ᶠ y in 𝓝 z.val, F y = 0 → slice f r y = 0 := hz.2
  have ht : component z ⊆ D.fibre r := by rintro _ ⟨w,_,rfl⟩; exact w.property
  have hu : Edge (fun x => V (pid a,x)) (Q.points (pid a) (q a)) (e '' component z) :=
    H a (component z) (component_locus hU hF hI z) ht
      (persistent_component hU hF hg hI z hz') ⟨z.val,⟨z,mem_connectedComponent,rfl⟩,hz.1.1⟩
  rw [component,image_image] at hu
  exact @hu

end DulacOmin.Cuts
