module

public import SharpLN.Primitive
public import SharpLN.PresentationDepth
public import SharpLN.UnaryCells

@[expose] public section

/-!
# Boolean presentations and unary partitions (§§8 and 9.1)

Use an arbitrary Boolean function of compact sets, evaluated after
a coordinatewise change of variables. A degree budget bounds both
the number of compact inputs and their individual degrees.
The total degree is thus at most the square of the budget.
In one dimension every monotone change of variables works.
-/

namespace SharpLN.Presentation

open LN Filtration Set TopologicalSpace

set_option autoImplicit false

noncomputable section

variable {A : Assignment} {g : ℝ → ℝ} {n F D N : ℕ}

def mapped (g : ℝ → ℝ) (x : RealSpace n) : RealSpace n := g ∘ x

/-- Membership in a presented set is determined by the membership
vector of the changed coordinates in the given compact sets. -/
def table (g : ℝ → ℝ) (A : Assignment) : Assignment :=
  fun n X F D => n ≤ F ∧ ∃ s : Finset (Compact n), s.card ≤ D ∧
    (∀ K ∈ s, K ∈ family A n F D) ∧
    ∀ x y, (∀ K ∈ s, mapped g x ∈ K ↔ mapped g y ∈ K) → (x ∈ X ↔ y ∈ X)

theorem table_mono {X : Set (RealSpace n)} {G c : ℕ}
    (h : table g A n X F D) (hf : F ≤ G) (hd : D ≤ c) : table g A n X G c := by
  obtain ⟨hn, s, hs, ht, he⟩ := h
  exact ⟨hn.trans hf, s, hs.trans hd, fun K hK => family_mono hf hd (ht K hK), he⟩

theorem table_leaf (hn : n ≤ F) {K : Compact n} (hK : K ∈ family A n F D) :
    table g A n (mapped g ⁻¹' (K : Set (RealSpace n))) F (D+1) := by
  refine ⟨hn, {K}, by simp, ?_, fun x y h => h K (Finset.mem_singleton_self _)⟩
  simpa using family_mono le_rfl (Nat.le_succ D) hK

theorem table_boolean {X : Set (RealSpace n)} (l : List (Set (RealSpace n)))
    (hn : n ≤ F) (hdep : Depends X l) (hp : ∀ Y ∈ l, table g A n Y F D) :
    table g A n X F (l.length*D) := by
  classical
  let I := l.toFinset
  have hp' : ∀ Y : I, table g A n Y.val F D :=
    fun Y => hp _ (List.mem_toFinset.mp Y.property)
  choose s hs hf he using fun Y : I => (hp' Y).2
  let t := Finset.univ.biUnion s
  have hsize : Fintype.card I ≤ l.length := by simpa only [Fintype.card_coe] using l.toFinset_card_le
  have hcount : t.card ≤ l.length * D := calc
    _ ≤ ∑ Y, (s Y).card := Finset.card_biUnion_le
    _ ≤ ∑ _Y : I, D := Finset.sum_le_sum fun i _ => hs i
    _ = Fintype.card I * D := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hsize
  refine ⟨hn, t, hcount, ?_, ?_⟩
  · intro K hK
    obtain ⟨Y, _, hK⟩ := Finset.mem_biUnion.mp hK
    have hl : 0 < l.length := List.length_pos_of_mem (List.mem_toFinset.mp Y.property)
    exact family_mono le_rfl (Nat.le_mul_of_pos_left _ hl) (hf Y K hK)
  · intro x y h
    apply hdep
    intro Y hY
    let z : I := ⟨Y, List.mem_toFinset.mpr hY⟩
    exact he z x y fun K hK => h K (Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, hK⟩)

private theorem line_preimage (hg : Monotone g) {S : Set (RealSpace 1)}
    (hs : IsPreconnected S) : IsPreconnected (mapped g ⁻¹' S) := by
  let v (x : RealSpace 1) := x 0
  let t (r : ℝ) : RealSpace 1 := fun _ => r
  have hv : Continuous v := continuous_apply 0
  have ht : Continuous t := continuous_pi fun _ => continuous_id
  have he (x : RealSpace 1) : t (v x) = x := funext fun j => by rw [Fin.eq_zero j]
  have h : IsPreconnected (g ⁻¹' (v '' S)) := isPreconnected_iff_ordConnected.mpr
    ((isPreconnected_iff_ordConnected.mp (hs.image v hv.continuousOn)).preimage_mono hg)
  have eqn : mapped g ⁻¹' S = t '' (g ⁻¹' (v '' S)) := by
    ext x
    constructor
    · intro hx
      exact ⟨v x, ⟨mapped g x, hx, rfl⟩, he x⟩
    · rintro ⟨r, ⟨y, hy, hy'⟩, rfl⟩
      change t (g r) ∈ S
      rwa [← hy', he]
  rw [eqn]
  exact h.image _ ht.continuousOn

theorem mapped_components (hg : Monotone g) {K : Compact 1} (hK : K ∈ family A 1 F D) :
    b₀ (mapped g ⁻¹' (K : Set (RealSpace 1))) ≤ D := by
  obtain ⟨q, rfl, hp, _⟩ := limit_terms (fun _ h => primitive_terms h) hK
  apply components_of_cover (fun i => mapped g ⁻¹' (q i : Set (RealSpace 1)))
    (fun i => line_preimage hg (hp i))
  intro x hx
  obtain ⟨i, hi, hx⟩ := (mem_parts _ _ _).mp hx
  exact ⟨i, hx, fun y hy => (mem_parts _ _ _).mpr ⟨i, hi, hy⟩⟩

/-- Sharp unary decomposition for any family of Boolean presentations.
Individual output costs are independent of all input costs and counts.
No measurability or definability of the compact inputs is needed. -/
theorem table_cells (hg : Monotone g) (X : Fin N → Set (RealSpace 1))
    (h : ∀ i, table g A 1 (X i) F D) :
    ∃ m ≤ 8*(N*D)*D+1, ∃ C : Decomposition X m, ∀ i B, Cost B 1 (C.part i) 2 6 := by
  classical
  choose s hs hK he using fun i => (h i).2
  let t := Finset.univ.biUnion s
  have hcount : t.card ≤ N * D := calc
    _ ≤ ∑ i, (s i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin N, D := Finset.sum_le_sum fun i _ => hs i
    _ = N*D := by simp
  let e := Fintype.equivFin t
  let Y (j : Fin (Fintype.card t)) := mapped g ⁻¹' ((e.symm j).val : Set (RealSpace 1))
  have hy : ∀ j, b₀ (Y j) ≤ D := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (e.symm j).property
    exact mapped_components hg (hK i _ hi)
  obtain ⟨m, hm, C, hc⟩ := Unary.cells_of_components Y hy
  have hcompat (i : Fin m) (j : Fin N) : C.part i ⊆ X j ∨ Disjoint (C.part i) (X j) := by
    by_cases hd : Disjoint (C.part i) (X j)
    · exact .inr hd
    obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp hd
    refine Or.inl fun y hy => (he j x y ?_).mp hx'
    intro K hK
    let z : t := ⟨K, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hK⟩⟩
    have hh := C.compatible i (e z)
    have he' : Y (e z) = mapped g ⁻¹' (K : Set (RealSpace 1)) := by simp [Y, z]
    rw [he'] at hh
    rcases hh with hh | hh
    · exact iff_of_true (hh hx) (hh hy)
    · exact iff_of_false (Set.disjoint_left.mp hh hx) (Set.disjoint_left.mp hh hy)
  let P : Decomposition X m := ⟨C.part, C.cell, C.connected, C.covers, C.separate, C.cylindrical, hcompat⟩
  have hh : Fintype.card t ≤ N * D := by simpa using hcount
  exact ⟨m, hm.trans (Nat.add_le_add_right (Nat.mul_le_mul_right D (Nat.mul_le_mul_left 8 hh)) 1),
    P, hc⟩

theorem table_components (hg : Monotone g) {X : Set (RealSpace 1)} (h : table g A 1 X F D) :
    b₀ X ≤ (↑(8*D*D+1) : ℕ∞) := by
  obtain ⟨m, hm, C, _⟩ := table_cells hg (fun _ : Fin 1 => X) (fun _ => h)
  rw [one_mul] at hm
  exact (C.components 0).trans (by exact_mod_cast hm)

end

end SharpLN.Presentation
