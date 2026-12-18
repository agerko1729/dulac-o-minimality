module

public import SharpLN.FormulaLanguage
public import Mathlib.Topology.Order.IntermediateValue

/-!
# From component counts to the interval form of o-minimality

On the real line each component contributes at most one open interval
and at most two endpoints. This gives separate polynomial bounds for
both types of pieces, conditional on the LN exponential component bound.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Unary

open LN Filtration Set

noncomputable section

/-- The nonempty open intervals of the line, allowing infinite endpoints. -/
inductive OpenInterval : Set ℝ → Prop
  | bounded {a b : ℝ} : a < b → OpenInterval (Ioo a b)
  | above (a : ℝ) : OpenInterval (Ioi a)
  | below (b : ℝ) : OpenInterval (Iio b)
  | whole : OpenInterval univ

/-- A disjoint partition by points and open intervals with separate size bounds. -/
def IntervalPartition (S : Set ℝ) (N : ℕ) : Prop :=
  ∃ P : Finset ℝ, ∃ I : Finset (Set ℝ),
    P.card ≤ 2 * N ∧ I.card ≤ N ∧
    (∀ J ∈ I, OpenInterval J ∧ Disjoint (P : Set ℝ) J) ∧
    (∀ J ∈ I, ∀ K ∈ I, J ≠ K → Disjoint J K) ∧
    S = (P : Set ℝ) ∪ ⋃ J ∈ I, J

/-- Remove only the finite endpoints actually in the component. -/
private theorem split {S : Set ℝ} (h : IsConnected S) :
    ∃ J : Set ℝ, (OpenInterval J ∨ J = ∅) ∧ J ⊆ S ∧
      ∀ x ∈ S, x ∉ J → x = sInf S ∨ x = sSup S := by
  by_cases hl : BddBelow S <;> by_cases hu : BddAbove S
  · refine ⟨Ioo (sInf S) (sSup S), ?_, h.Ioo_csInf_csSup_subset hl hu, ?_⟩
    · by_cases hab : sInf S < sSup S
      · exact .inl (.bounded hab)
      · exact .inr (Ioo_eq_empty hab)
    · intro x hx hj
      rcases (csInf_le hl hx).eq_or_lt with he | ha
      · exact .inl he.symm
      exact .inr (le_antisymm (le_csSup hu hx) (le_of_not_gt fun hb => hj ⟨ha, hb⟩))
  · exact ⟨Ioi (sInf S), .inl (.above _), h.2.Ioi_csInf_subset hl hu,
      fun x hx hj => .inl (le_antisymm (le_of_not_gt hj) (csInf_le hl hx))⟩
  · exact ⟨Iio (sSup S), .inl (.below _), h.2.Iio_csSup_subset hl hu,
      fun x hx hj => .inr (le_antisymm (le_csSup hu hx) (le_of_not_gt hj))⟩
  · rw [h.2.eq_univ_of_unbounded hl hu]
    exact ⟨univ, .inl .whole, Subset.rfl, fun x _ hj => (hj (mem_univ x)).elim⟩

/-- Evaluate the single free coordinate. -/
def trace (X : Set (RealSpace 1)) : Set ℝ := {x | (fun _ => x) ∈ X}

/-- No definability is needed to split a set with finitely many components. -/
theorem partition_of_components {X : Set (RealSpace 1)} {N : ℕ} (h : b₀ X ≤ N) :
    IntervalPartition (trace X) N := by
  classical
  let T := ConnectedComponents X
  change ENat.card T ≤ N at h
  have : Finite T := by
    rcases finite_or_infinite T with hf | hi
    · exact hf
    · rw [ENat.card_eq_top_of_infinite] at h
      simp at h
  let _ := Fintype.ofFinite T
  have hc : Fintype.card T ≤ N := by
    simpa only [ENat.card_eq_coe_fintype_card, Nat.cast_le] using h
  choose r hr using (ConnectedComponents.surjective_coe (α := X))
  let f : X → ℝ := fun x => x.val 0
  have hf : Continuous f := (continuous_apply 0).comp continuous_subtype_val
  have hid (x : X) : (fun _ => f x) = x.val := by
    funext i
    rw [Fin.eq_zero i]
  let C (i : T) := f '' connectedComponent (r i)
  have hconn (i : T) : IsConnected (C i) :=
    isConnected_connectedComponent.image f hf.continuousOn
  have hunique {i j : T} {x : ℝ} (hi : x ∈ C i) (hj : x ∈ C j) : i = j := by
    obtain ⟨y, hy, rfl⟩ := hi
    obtain ⟨z, hz, he⟩ := hj
    have : z = y := Subtype.ext (by rw [← hid z, ← hid y, he])
    subst z
    rw [← hr i, ← hr j]
    exact (ConnectedComponents.coe_eq_coe'.mpr hy).symm.trans
      (ConnectedComponents.coe_eq_coe'.mpr hz)
  have hcover (x : ℝ) : x ∈ trace X ↔ ∃ i, x ∈ C i := by
    constructor
    · intro hx
      let y : X := ⟨fun _ => x, hx⟩
      exact ⟨ConnectedComponents.mk y, y, ConnectedComponents.coe_eq_coe'.mp (hr _).symm, rfl⟩
    · rintro ⟨i, y, _, rfl⟩
      change (fun _ => f y) ∈ X
      rw [hid]
      exact y.property
  choose J hJ hsub hends using fun i => split (hconn i)
  let p (i : T) := ({sInf (C i), sSup (C i)} : Finset ℝ).filter (fun x => x ∈ C i \ J i)
  have hp (i : T) (x : ℝ) : x ∈ p i ↔ x ∈ C i ∧ x ∉ J i := by
    simp only [p, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, mem_sdiff]
    exact ⟨And.right, fun hx => ⟨hends i x hx.1 hx.2, hx⟩⟩
  let P := Finset.univ.biUnion p
  let I := (Finset.univ.image J).erase ∅
  have hi {K : Set ℝ} (hk : K ∈ I) : ∃ i, J i = K := by
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hk).2
    exact ⟨i, he⟩
  refine ⟨P, I, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      P.card ≤ ∑ i : T, (p i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : T, 2 := Finset.sum_le_sum fun i _ =>
        (Finset.card_filter_le _ _).trans Finset.card_le_two
      _ = 2 * Fintype.card T := by simp [mul_comm]
      _ ≤ 2 * N := Nat.mul_le_mul_left _ hc
  · exact Finset.card_erase_le.trans (Finset.card_image_le.trans hc)
  · intro K hk
    obtain ⟨i, rfl⟩ := hi hk
    refine ⟨(hJ i).resolve_right (Finset.mem_erase.mp hk).1, Set.disjoint_left.mpr ?_⟩
    intro x hx hy
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxj, hnj⟩ := (hp j x).mp hj
    exact hnj (hunique (hsub i hy) hxj ▸ hy)
  · intro K hk L hl hkl
    obtain ⟨i, rfl⟩ := hi hk
    obtain ⟨j, rfl⟩ := hi hl
    exact Set.disjoint_left.mpr fun _ hx hy => hkl (congrArg J (hunique (hsub i hx) (hsub j hy)))
  · ext x
    rw [hcover, mem_union, mem_iUnion₂]
    constructor
    · rintro ⟨i, hx⟩
      by_cases hy : x ∈ J i
      · exact .inr ⟨J i, Finset.mem_erase.mpr ⟨Set.Nonempty.ne_empty ⟨x, hy⟩,
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩, hy⟩
      · exact .inl (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hp i x).mpr ⟨hx, hy⟩⟩)
    · rintro (hx | ⟨K, hk, hx⟩)
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
        exact ⟨i, ((hp i x).mp hi).1⟩
      · obtain ⟨i, rfl⟩ := hi hk
        exact ⟨i, hsub i hx⟩

/-- One primitive recursive exponent controls all costs on the line. -/
theorem cost_partitions (hb : LNExpBound) :
    ∃ E : ℕ → ℕ, Primrec E ∧ Monotone E ∧
      ∀ X F D, Cost (Atoms 0) 1 X F D → IntervalPartition (trace X) ((D+2)^E F) := by
  obtain ⟨E, he, hm, h⟩ := hb
  exact ⟨E, he, hm, fun X F D hx => partition_of_components (h 1 X F D hx)⟩

/-- Uniform in the graph budget, binder depth, and polynomial coefficients.
Every named formula has an admissible budget by Formula.Expr.named_admitted. -/
theorem formula_partitions (hb : LNExpBound) :
    ∃ E : ℕ → ℕ, Primrec E ∧ Monotone E ∧
      ∀ K v (p : Formula.Expr 1), p.Admitted (Atoms 0) K → p.context ≤ v →
        IntervalPartition (trace p.meaning) ((p.degree+2)^E (K+v+1)) := by
  obtain ⟨E, he, hm, h⟩ := cost_partitions hb
  exact ⟨E, he, hm, fun K v p hp hv => h _ _ _ (p.cost hp hv)⟩

theorem definable_partition (hb : LNExpBound) {X : Set (RealSpace 1)}
    (hX : Filtration.Definable X) : ∃ N, IntervalPartition (trace X) N := by
  obtain ⟨E, _, _, h⟩ := cost_partitions hb
  obtain ⟨F, D, hx⟩ := hX
  exact ⟨_, h X F D hx⟩

end

end SharpLN.Unary
