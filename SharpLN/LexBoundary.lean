module

public import SharpLN.BoundaryLimits
public import SharpLN.Primitive

@[expose] public section

/-!
# Fiber extrema on a prescribed compact component (§6)

A lexicographic maximum exists even without a bound on
the number of components. If the projected point belongs
to the boundary, every connected piece through the maximum
in the source is subject to two local obstructions.
-/

namespace SharpLN.Presentation

open LN Set
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n m : ℕ}

/-- Strict improvement in the first coordinate that changes. -/
def Improves (x y : RealSpace m) : Prop :=
  ∃ i : Fin m, (∀ j : Fin m, j < i → y j = x j) ∧ x i < y i

private theorem extremum_prefix {S : Set (RealSpace m)} (hS : IsCompact S)
    (hs : S.Nonempty) (k : ℕ) (hk : k ≤ m) :
    ∃ x ∈ S, ∀ y ∈ S, ∀ i : Fin m, i.val < k →
      (∀ j : Fin m, j < i → y j = x j) → y i ≤ x i := by
  induction k with
  | zero =>
    obtain ⟨x,hx⟩ := hs
    exact ⟨x,hx,by omega⟩
  | succ k ih =>
    obtain ⟨x,hx,hmax⟩ := ih (by omega)
    let a : Fin m := ⟨k,by omega⟩
    let T := ⋂ (j : Fin m) (_ : j.val < k), {v : RealSpace m | v j = x j}
    have hc : IsClosed T := isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply j) continuous_const
    obtain ⟨z,⟨hz,hz'⟩,hmax'⟩ := (hS.inter_right hc).exists_isMaxOn
      ⟨x,hx,by simp [T]⟩ (continuous_apply a).continuousOn
    have he (j : Fin m) (hj : j.val < k) : z j = x j := mem_iInter₂.mp hz' j hj
    refine ⟨z,hz,?_⟩
    intro y hy i hi he'
    by_cases hh : i.val < k
    · rw [he i hh]
      exact hmax y hy i hh (fun j hj => (he' j hj).trans (he j (by omega)))
    · have ha : i = a := Fin.ext (by dsimp [a]; omega)
      subst i
      exact hmax' ⟨hy,mem_iInter₂.mpr (fun j hj => (he' j hj).trans (he j hj))⟩

theorem lex_extremum {S : Set (RealSpace m)} (hS : IsCompact S) (hs : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ Improves x y := by
  obtain ⟨x,hx,h⟩ := extremum_prefix hS hs m le_rfl
  exact ⟨x,hx,fun y hy ⟨i,he,hl⟩ => (h y hy i i.isLt he).not_gt hl⟩

/-- A local alternative that is impossible at a fiber extremum
over a boundary point. -/
def RegularLift (S : Set (RealSpace m)) (e : Fin n ↪ Fin m) (z : RealSpace m) : Prop :=
  ∃ C ⊆ S, z ∈ C ∧ IsPreconnected C ∧
    (project e z ∈ interior (project e '' C) ∨
      ∃ y ∈ C, project e y = project e z ∧ Improves z y)

theorem RegularLift.mono {S T : Set (RealSpace m)} {e : Fin n ↪ Fin m} {z : RealSpace m}
    (h : RegularLift S e z) (hs : S ⊆ T) : RegularLift T e z := by
  obtain ⟨C,hC,hr⟩ := h
  exact ⟨C,hC.trans hs,hr⟩

theorem boundary_extremum (K : Compact m) (e : Fin n ↪ Fin m) (x : (K : Set (RealSpace m)))
    {q : RealSpace n} (hq : q ∈ rim univ (projected e K x)) :
    ∃ z ∈ connectedComponentIn (K : Set (RealSpace m)) x,
      project e z = q ∧ ¬ RegularLift K e z := by
  let B := connectedComponentIn (K : Set (RealSpace m)) x
  have hB : IsCompact B := by
    have : CompactSpace (K : Set (RealSpace m)) := isCompact_iff_compactSpace.mp K.isCompact
    unfold B
    rw [connectedComponentIn_eq_image x.property]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  rw [rim,coe_projected] at hq
  obtain ⟨u,hu,hu'⟩ := hq.1
  obtain ⟨z,⟨hz,he⟩,hmax⟩ := lex_extremum
    (hB.inter_right (isClosed_eq (continuous_project e) continuous_const))
    (show (B ∩ {v | project e v = q}).Nonempty from ⟨u,hu,hu'⟩)
  change project e z = q at he
  refine ⟨z,hz,he,?_⟩
  rintro ⟨C,hC,hzC,hconn,halt⟩
  have hs : C ⊆ B := by
    unfold B
    rw [connectedComponentIn_eq hz]
    exact hconn.subset_connectedComponentIn hzC hC
  rcases halt with h | ⟨y,hy,he',hi⟩
  · have hv := interior_mono (image_mono hs) h
    rw [he] at hv
    have hc : q ∈ closure (project e '' B)ᶜ := closure_mono (fun _ h => h.2) hq.2
    rw [closure_compl] at hc
    exact hc hv
  · exact hmax y ⟨hs hy,he'.trans he⟩ hi

end

end SharpLN.Presentation
