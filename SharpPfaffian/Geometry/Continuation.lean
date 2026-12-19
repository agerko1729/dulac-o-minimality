module

public import SharpPfaffian.Geometry.Scalar
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-!
# One-variable continuation along a connected fiber

A row locally given by analytic functions of a single
coordinate is single-valued in that coordinate on each
connected component. Intersections of intervals are connected,
so agreeing germs glue on the whole overlap.
-/

namespace SharpLN.Triangular

open LN Presentation Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {X : Type*} [TopologicalSpace X] {p : ℕ}
  {t : X → ℝ} {r : X → RealSpace p} {x y z : X}

/-- One analytic function on an open interval agrees
with the row near both points. -/
def Continuation (t : X → ℝ) (r : X → RealSpace p) (x y : X) :=
  ∃ (I : Set ℝ) (g : ℝ → RealSpace p), IsOpen I ∧ IsPreconnected I ∧
    t x ∈ I ∧ t y ∈ I ∧ AnalyticOnNhd ℝ g I ∧
    r =ᶠ[𝓝 x] g ∘ t ∧ r =ᶠ[𝓝 y] g ∘ t

namespace Continuation

theorem symm (h : Continuation t r x y) : Continuation t r y x := by
  obtain ⟨I,g,ho,hc,hx,hy,hg,he,he'⟩ := h
  exact ⟨I,g,ho,hc,hy,hx,hg,he',he⟩

theorem eq (h : Continuation t r x y) (he : t x = t y) : r x = r y := by
  obtain ⟨I,g,_,_,_,_,_,hx,hy⟩ := h
  exact hx.self_of_nhds.trans ((congrArg g he).trans hy.self_of_nhds.symm)

theorem trans (h : Continuation t r x y) (h' : Continuation t r y z)
    (ht : Continuous t) (ho : IsOpenMap t) : Continuation t r x z := by
  classical
  obtain ⟨I,f,hi,ci,hx,hy,hf,hx',hy'⟩ := h
  obtain ⟨J,g,hj,cj,hyj,hz,hg,hyj',hz'⟩ := h'
  have he : f =ᶠ[𝓝 (t y)] g := by
    obtain ⟨V,hV,hoV,hyV⟩ := mem_nhds_iff.mp (hy'.symm.trans hyj')
    filter_upwards [(ho V hoV).mem_nhds (mem_image_of_mem _ hyV)] with s hs
    obtain ⟨u,hu,rfl⟩ := hs
    exact hV hu
  have hc : IsPreconnected (I ∩ J) :=
    isPreconnected_iff_ordConnected.mpr ((isPreconnected_iff_ordConnected.mp ci).inter
      (isPreconnected_iff_ordConnected.mp cj))
  have he' := (hf.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hg.mono inter_subset_right) hc ⟨hy,hyj⟩ he
  let a := fun s => if s ∈ I then f s else g s
  have h₁ : EqOn f a I := fun s hs => by simp [a,hs]
  have h₂ : EqOn g a J := by
    intro s hs
    by_cases hs' : s ∈ I
    · exact (he' ⟨hs',hs⟩).symm.trans (h₁ hs')
    · simp [a,hs']
  refine ⟨I ∪ J,a,hi.union hj,ci.union' ⟨_,hy,hyj⟩ cj,Or.inl hx,Or.inr hz,?_,?_,?_⟩
  · intro u hu
    exact hu.elim (fun hu => (hf.congr hi h₁) _ hu) (fun hu => (hg.congr hj h₂) _ hu)
  · exact hx'.trans (Filter.mem_of_superset ((hi.preimage ht).mem_nhds hx) fun _ hu => h₁ hu)
  · exact hz'.trans (Filter.mem_of_superset ((hj.preimage ht).mem_nhds hz) fun _ hu => h₂ hu)

theorem locally (h : Continuation t r x x) (ht : Continuous t) :
    ∀ᶠ y in 𝓝 x, Continuation t r x y := by
  obtain ⟨I,g,ho,hc,hx,_,hg,he,_⟩ := h
  obtain ⟨V,hV,hvo,hxV⟩ := mem_nhds_iff.mp he
  filter_upwards [(ho.preimage ht).mem_nhds hx,hvo.mem_nhds hxV] with y hy hyv
  exact ⟨I,g,ho,hc,hx,hy,hg,he,Filter.mem_of_superset (hvo.mem_nhds hyv) hV⟩

theorem of_component {U : Set X} (ht : Continuous t) (ho : IsOpenMap t) (hu : IsOpen U)
    (hr : ∀ x ∈ U, Continuation t r x x) (hx : x ∈ U) (hy : y ∈ connectedComponentIn U x) :
    Continuation t r x y := by
  let P := {z ∈ U | Continuation t r x z}
  let Q := {z ∈ U | ¬ Continuation t r x z}
  have hp : IsOpen P := isOpen_iff_mem_nhds.mpr fun z hz => by
    filter_upwards [hu.mem_nhds hz.1,(hr z hz.1).locally ht] with w hw he
    exact ⟨hw,hz.2.trans he ht ho⟩
  have hq : IsOpen Q := isOpen_iff_mem_nhds.mpr fun z hz => by
    filter_upwards [hu.mem_nhds hz.1,(hr z hz.1).locally ht] with w hw he
    exact ⟨hw,fun hn => hz.2 (hn.trans he.symm ht ho)⟩
  have hdis : Disjoint P Q := Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
  have hsub : connectedComponentIn U x ⊆ P ∪ Q := by
    intro z hz
    have hu := connectedComponentIn_subset _ _ hz
    by_cases he : Continuation t r x z
    · exact .inl ⟨hu,he⟩
    · exact .inr ⟨hu,he⟩
  have hne : (connectedComponentIn U x ∩ P).Nonempty := ⟨x,mem_connectedComponentIn hx,hx,hr _ hx⟩
  exact (isPreconnected_connectedComponentIn.subset_left_of_subset_union hp hq hdis hsub hne hy).2

end Continuation
end
end SharpLN.Triangular
