module

public import SharpLN.PolyLevels

/-!
# Polynomial incidence tests and projections

The incidence estimate allows arbitrary degree-two equations. In
particular, one may impose affine sections together with the
quadratic equation for a sphere. For projections, one existential
block does not increase the component bound in the ambient dimension.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent

open Set MvPolynomial

variable {m k D : ℕ} {S : Set (E m)}

/-- Intersect the piece with the common zero set of the added tests. -/
def incidence (S : Set (E m)) (t : Finset (MvPolynomial (Fin m) ℝ)) : Set (E m) :=
  {x | x ∈ S ∧ ∀ p ∈ t, eval (coords x) p = 0}

theorem SignBudget.incidence_cost (h : SignBudget coords S D)
    (t : Finset (MvPolynomial (Fin m) ℝ)) (ht : t.card ≤ k + 1)
    (hd : ∀ p ∈ t, p.totalDegree ≤ 2) :
    SignBudget coords (incidence S t) (D + k + 2) := by
  classical
  obtain ⟨s, hn, hs, htest⟩ := h
  refine ⟨s ∪ t, (Finset.card_union_le _ _).trans (by omega), ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hs p hp).trans (by omega)
    · exact (hd p hp).trans (by omega)
  · intro x y he
    have hm := htest x y (fun p hp => he p (Finset.mem_union_left t hp))
    have hz (p) (hp : p ∈ t) := (he p (Finset.mem_union_right s hp)).2
    exact ⟨fun h => ⟨hm.mp h.1, fun p hp => (hz p hp).mp (h.2 p hp)⟩,
      fun h => ⟨hm.mpr h.1, fun p hp => (hz p hp).mpr (h.2 p hp)⟩⟩

/-- All isolated incidences, even in the presence of other,
positive-dimensional parts of the section. -/
theorem SignBudget.incidence_bound (h : SignBudget coords S D)
    (t : Finset (MvPolynomial (Fin m) ℝ)) (ht : t.card ≤ k + 1)
    (hd : ∀ p ∈ t, p.totalDegree ≤ 2) :
    (isolated (incidence S t)).encard ≤ ((D + k + 4) ^ componentExponent m : ℕ) := by
  apply (h.incidence_cost t ht hd).isolated_bound.trans
  have hb (d : ℕ) : (d + 1) * (2 * d ^ 2 + 2) ^ m ≤ (d + 2) ^ componentExponent m :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2 * d ^ 2 + 2 ≤ 2 * d ^ 2 + 3) m)).trans
      (level_cost m d)
  exact_mod_cast hb (D + k + 2)

/-- A continuous image needs at most as many components as its source. -/
theorem image_component_bound {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {f : X → Y} (hf : ContinuousOn f A) :
    ENat.card (ConnectedComponents ↥(f '' A)) ≤ ENat.card (ConnectedComponents A) := by
  let g : A → ↥(f '' A) := fun x => ⟨f x.val, x.val, x.property, rfl⟩
  have hc : Continuous g := (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk _
  have h (q : ConnectedComponents ↥(f '' A)) : ∃ x : A, ConnectedComponents.mk (g x) = q := by
    obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe q
    obtain ⟨x, hx, he⟩ := v.2
    exact ⟨⟨x, hx⟩, congrArg ConnectedComponents.mk (Subtype.ext he)⟩
  choose x he using h
  have hi : Function.Injective (ConnectedComponents.mk ∘ x) := by
    intro u v hv
    have hmem := ConnectedComponents.coe_eq_coe'.mp hv
    have hmem' : g (x u) ∈ connectedComponent (g (x v)) :=
      hc.image_connectedComponent_subset _ ⟨x u, hmem, rfl⟩
    exact (he u).symm.trans ((ConnectedComponents.coe_eq_coe'.mpr hmem').trans (he v))
  exact ENat.card_le_card_of_injective hi

/-- Includes arbitrary coordinate projections of Boolean sign tests. -/
theorem SignBudget.image_bound {Y : Type*} [TopologicalSpace Y] {f : E m → Y}
    (h : SignBudget coords S D) (hf : ContinuousOn f S) :
    ENat.card (ConnectedComponents ↥(f '' S)) ≤ ((D + 2) ^ componentExponent m : ℕ) :=
  (image_component_bound hf).trans
    (SignBudget.polynomial_bound (PiLp.homeomorph 2 (fun _ : Fin m => ℝ)) h)

end SharpLN.FiberDescent
