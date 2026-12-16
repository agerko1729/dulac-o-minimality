module

/-
Copyright (C) 2026 by Alex Gerko.
Adapted from Hilbert16/Interior/PlaneStrata.lean and ProjectedEdges.lean
at b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2 of
https://github.com/agerko1729/hilbert-16-uniform (0BSD).
-/

public import DulacOmin.EdgeLocus
public import DulacOmin.EdgeCover
public import Hilbert16.Interior.ProjectedEdges

@[expose] public section

/-!
# Uniform monotone cuts for the Hilbert16 partition

We strengthen the Hilbert16 rim stratification to return horizontal
graphs and a single family of tangent tests. At each regular step the
differential of the actual auxiliary equation is available. Compact
analytic extension makes the test jointly definable there. The
regular-cover induction only takes finite unions of tests.
-/

noncomputable section
open Set Function Filter Dulac Hilbert16 Hilbert16.Geometry Hilbert16.Interior.Bridge
open Hilbert16.RegularCover Hilbert16.GlobalGraph Hilbert16.Geometry.PlaneTests
open Hilbert16.TangentDirections Hilbert16.Projection
open scoped Topology

namespace DulacOmin.Cuts

variable {α P X Y Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {D : Datum P X Z} {u w : P × X → Plane} {K : Set (P × X)}
  {p : α → P} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {T : Set Atom} {pid : α → A} {V : A × Plane → Plane}

variable (hv : DefMap T univ V) (hV : ∀ a, AnalyticOnNhd ℝ (fun y => V (pid a,y)) univ)
  (h : EdgeData D u w K p (fun a x => V (pid a,x))) {F : P × X → Y}

include hv hV h in
theorem masked (hF : AnalyticOnNhd ℝ F K) (B : Y →L[ℝ] X) (k : Finset (Option Label)) :
    let t := PlaneTests.fullTest F u w B
    let d := Mask.margin (minor F B) t k
    let f := Mask.eqn D.f t k
    (cover T pid V p u).good (persistent (fun a => {x ∈ edge D u a | 0 < d (a,x)}) F f) := by
  classical
  let t := PlaneTests.fullTest F u w B
  let d := Mask.margin (minor F B) t k
  let f := Mask.eqn D.f t k
  have ht (z) (hz : z ∈ K) (i) : AnalyticAt ℝ (t i) z :=
    PlaneTests.analytic_fullTest (hF z hz) (h.data.analytic z hz) (h.analytic z hz) i
  have hd : AnalyticOnNhd ℝ d K := fun z hz => Mask.analytic_margin (analytic_minor (hF z hz)) (ht z hz)
  have hf : AnalyticOnNhd ℝ f K := fun z hz => Mask.analytic_eqn (h.data.eqn z hz) (ht z hz)
  let U := D.dom.restrict d (hd.mono h.data.inside)
  have hU : U.U ⊆ K := fun _ hz => h.data.inside hz.1
  let G : Datum P X Y := ⟨U,F,hF.mono hU⟩
  have hG : G.FullRank := by
    intro p x hx y
    have he := (Mask.positive.mp hx.1.2).1
    obtain ⟨u,hu⟩ := ((determinant_ne_zero _).mp he).2 y
    exact ⟨B u,hu⟩
  have hb : G.ComponentBound := by
    apply G.presentation_basic.bound_of_compact h.data.compact _ hU
    intro z hz
    exact (hF z hz).prod (analyticAt_pi_iff.mpr fun i => Fin.cases (hd z hz)
      (fun j => h.data.margins j z hz) i)
  let s := fun a => {x ∈ edge D u a | 0 < d (a,x)}
  have hs : ∀ p x, x ∈ s p → (p,x) ∈ G.dom.U := fun _ _ hx => ⟨hx.1.1.1,hx.2⟩
  obtain ⟨Q,hQ⟩ := compact_tangentTests hv h.data.compact hF h.data.analytic
  choose q hmark using fun a => hQ (pid a) (p a)
  refine marked_regular Q q hb hG hs (hf.mono hU) ?_
  rintro a T hl hT h₀ ⟨z,hz,he⟩
  have hu (x) (hx : x ∈ T) : (p a,x) ∈ K := hU (hT hx).1
  have hp (x) (hx : x ∈ T) := Mask.positive.mp (hT hx).1.2
  have hq (x) (hx : x ∈ T) := Mask.zero.mp (h₀ _ hx)
  have hi : T ⊆ D.fibre (p a) := fun _ hx => ⟨(hT hx).1.1,(hq _ hx).1⟩
  have hnr : LowRank (slice F (p a)) (slice u (p a)) z := lowRank_at_edge hl
    (fun x hx => (h.data.analytic _ (hu x hx)).comp (analyticAt_const.prod analyticAt_id))
    hz (fun h' => he.1.2 (interior_mono (image_mono hi) h'))
  have hm (x) (hx : x ∈ T) : t none (p a,x) = 0 ↔ LowRank (slice F (p a)) (slice u (p a)) x :=
    fullTest_zero (hF _ (hu x hx)) (h.data.analytic _ (hu x hx))
  have hn : none ∉ k := fun h' => (hp z hz).2 none h' ((hm z hz).mpr hnr)
  have he : ∀ x ∈ T, LowRank (slice F (p a)) (slice u (p a)) x := fun x hx =>
    (hm x hx).mp ((hq x hx).2 none hn)
  have hZ (x) (hx : x ∈ T) :
      ¬Crossing (slice F (p a)) (slice u (p a)) (fun y => V (pid a,y)) x →
        u (p a,x) ∈ Q.points (pid a) (q a) := hmark a x (hu x hx) (hT hx).2
  intro γ l r harc
  refine tests_edge (F := F) (B := B) (w := w) (hV a) hZ hl (fun x hx => hF _ (hu x hx))
    (fun x hx => h.data.analytic _ (hu x hx)) (fun x hx => (hp x hx).1)
    (fun x hx => h.velocity _ _ (hi hx)) he ?_ harc
  intro b
  by_cases hb : some b ∈ k
  · exact Or.inr fun x hx => (hp x hx).2 (some b) hb
  exact Or.inl fun x hx => (hq x hx).2 (some b) hb

include hv hV h in
theorem step (hF : AnalyticOnNhd ℝ F K) : Step (cover T pid V p u) K (edge D u) F := by
  classical
  let A := MinorIndex X Y × Finset (Option Label)
  let b := fun i : A => columns i.1
  let t := fun i => PlaneTests.fullTest F u w (b i)
  let d := fun i => Mask.margin (minor F (b i)) (t i) i.2
  let f := fun i => Mask.eqn D.f (t i) i.2
  let s := fun i a => {x ∈ edge D u a | 0 < d i (a,x)}
  refine ⟨A,inferInstance,f,s,?_,?_,fun i => masked hv hV h hF (b i) i.2⟩
  · exact fun i z hz => Mask.analytic_eqn (h.data.eqn z hz) (fun j =>
      PlaneTests.analytic_fullTest (hF z hz) (h.data.analytic z hz) (h.analytic z hz) j)
  intro r x hx
  obtain ⟨i,hi⟩ := exists_columns_bijective hx.2.2
  have hm : minor F (columns i) (r,x) ≠ 0 := (determinant_ne_zero _).mpr hi
  obtain ⟨k,hk,he⟩ := Mask.choose (f := PlaneTests.fullTest F u w (columns i)) hm hx.1.1.2
  exact ⟨(i,k),⟨hx.1,hk⟩,he⟩


include hv hV h in
theorem stratification :
    Family T pid V (fun a => rim (output D p u a)) := by
  have hn := of_regular (cover T pid V p u) h.data.compact (s := edge D u)
    (fun _ _ hx => h.data.inside hx.1.1) (fun _ _ _ _ _ hF => step hv hV h hF)
  refine Family.mono hn (fun a => ?_)
  rintro _ ⟨⟨x,hx,rfl⟩,he⟩
  exact ⟨x,⟨hx,he⟩,rfl⟩

include hv hV in
theorem projected {G : α → Set (Plane × Plane)} (h : Presented G)
    (hvel : ∀ a x, x ∈ G a → agrees x.2 (V (pid a, x.1))) :
    Family T pid V (fun a => rim (Prod.fst '' G a)) := by
  induction h with
  | empty =>
    simpa [rim] using (Family.empty (T := T) (pid := pid) (V := V))
  | basic h =>
    obtain ⟨D,p,f,K,h⟩ := h
    let u := Prod.fst ∘ f
    let w := Prod.snd ∘ f
    have hu : CompactData D u K :=
      ⟨h.compact,h.inside,h.eqn,h.margins,fun z hz => analyticAt_fst.comp (h.analytic z hz)⟩
    have he : EdgeData D u w K p (fun a x => V (pid a,x)) :=
      ⟨hu,fun z hz => analyticAt_snd.comp (h.analytic z hz),fun a x hx => hvel a _ ⟨x,hx,rfl⟩⟩
    apply (stratification hv hV he).mono
    intro a
    rw [show Prod.fst '' output D p f a = output D p u a from image_image ..]
  | union _ _ ih ih' =>
    have hn := ih (fun a x hx => hvel a x (Or.inl hx))
    have hm := ih' (fun a x hx => hvel a x (Or.inr hx))
    refine (hn.union hm).mono (fun a => ?_)
    rw [image_union]
    exact rim_union ..


open Hilbert16.Connector Hilbert16.Geometry.Edges

include hv hV in
theorem polynomial {d : ℕ} {s : α → Set Plane} (hs : Presented s) (p : α → Data d)
    (hp : ∀ a, (fun y => V (pid a,y)) = system (p a)) :
    Family T pid V (fun a => rim (s a)) := by
  let b := fun a => (‖p a‖+1)⁻¹
  let q := fun a => b a • p a
  have hb (a) : 0 < b a := by unfold b; positivity
  have hn (a) : q a ∈ Metric.closedBall 0 1 := by
    rw [mem_closedBall_zero_iff]
    unfold q
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hb a)]
    exact (inv_mul_le_iff₀ (by positivity : 0 < ‖p a‖+1)).mpr (by linarith)
  have hq := Basic.parameter (isCompact_closedBall _ _) hn
  let S := fun a => Edges.lift '' (s a ×ˢ {q a})
  have ht : Presented S := (hs.prod (.basic hq)).map _ analytic_lift
  have hvel (a) : ∀ x ∈ S a, agrees x.2 (V (pid a,x.1)) := by
    rintro _ ⟨⟨z,r⟩,⟨_,rfl⟩,rfl⟩
    have eqn : V (pid a,z) = system (p a) z := congrFun (hp a) z
    exact ⟨b a,(hb a).ne', (CutGraph.system_scale _ _ _).trans (congrArg (b a • ·) eqn.symm)⟩
  have he (a) : Prod.fst '' S a = s a := by
    ext z
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact hy.1
    intro hz
    exact ⟨_,⟨(z,q a),⟨hz,rfl⟩,rfl⟩,rfl⟩
  simpa only [he] using projected hv hV ht hvel

/-- Arbitrary labels are allowed, including the non-definable assignments
made by the passage atlas. Only the test relation is required to be definable. -/
theorem edgeCover {d : ℕ} {s : α → Set Plane} (hv : DefMap T univ V) (hs : Presented s)
    (pid : α → A) (hp : ∀ a, ∃ q : Data d, (fun y => V (pid a, y)) = system q) :
    ∃ (m : ℕ) (D : Monotone.Tests T V), ∀ a,
      ∃ (b : D.label.X) (c : Fin m → Set Plane),
        (∀ i, Edge (fun y => V (pid a, y)) (D.points (pid a) b) (c i)) ∧
        ∀ y ∈ rim (s a), (V (pid a, y)).1 ≠ 0 → ∃ i, y ∈ c i := by
  choose p hp using hp
  have hV (a) : AnalyticOnNhd ℝ (fun y => V (pid a, y)) univ := by
    rw [hp a]
    intro y _
    exact analyticAt_snd.comp ((analytic_lift (y, p a)).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl)
  obtain ⟨n, Q, h⟩ := polynomial hv hV hs p hp
  refine ⟨n, Q, fun a => ?_⟩
  obtain ⟨b, hb⟩ := h a
  obtain ⟨c, hc, hk⟩ := hb.enumerate
  exact ⟨b, c, hc, fun y hy _ => hk y hy⟩

end DulacOmin.Cuts
