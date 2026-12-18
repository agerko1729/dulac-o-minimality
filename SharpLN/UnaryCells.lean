module

public import SharpLN.Unary
public import SharpLN.Cells

/-!
# Compatible cells on the real line

If each of N input sets has at most M connected components, cut the
line at all endpoints of their interval partitions. The resulting
cylindrical decomposition has at most 8NM + 1 cells and each cell
has cost (2,6), independently of N, M and the endpoints. This gives
the one-dimensional case of sharp cellular decomposition from the
unary component estimate alone.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Unary

open LN Filtration Set

noncomputable section

/-- The points agree in position relative to all marked endpoints. -/
private def Same (T : Finset ℝ) (x y : ℝ) : Prop :=
  ∀ t ∈ T, (x < t ↔ y < t) ∧ (t < x ↔ t < y)

private theorem marks_interval {J : Set ℝ} (h : OpenInterval J) :
    ∃ T : Finset ℝ, T.card ≤ 2 ∧ ∀ x y, Same T x y → x ∈ J → y ∈ J := by
  cases h with
  | @bounded a b hab =>
    refine ⟨{a,b}, Finset.card_le_two, fun x y h hx => ?_⟩
    exact ⟨(h a (by simp)).2.mp hx.1, (h b (by simp)).1.mp hx.2⟩
  | above a => exact ⟨{a}, by simp, fun x y h => (h a (by simp)).2.mp⟩
  | below b => exact ⟨{b}, by simp, fun x y h => (h b (by simp)).1.mp⟩
  | whole => exact ⟨∅, by simp, fun _ _ _ _ => mem_univ _⟩

private theorem marks {S : Set ℝ} {M : ℕ} (h : IntervalPartition S M) :
    ∃ T : Finset ℝ, T.card ≤ 4*M ∧ ∀ x y, Same T x y → x ∈ S → y ∈ S := by
  classical
  obtain ⟨P, I, hp, hi, hj, _, rfl⟩ := h
  choose U hu hU using fun J : I => marks_interval (hj J J.property).1
  refine ⟨P ∪ Finset.univ.biUnion U, ?_, ?_⟩
  · have hb : (Finset.univ.biUnion U).card ≤ 2 * I.card := calc
      _ ≤ ∑ j : I, (U j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : I, 2 := Finset.sum_le_sum (fun j _ => hu j)
      _ = 2 * I.card := by simp [mul_comm]
    have := Finset.card_union_le P (Finset.univ.biUnion U)
    omega
  · intro x y hxy hx
    rcases hx with hx | hx
    · have h := hxy x (Finset.mem_union_left _ hx)
      have he : x = y := le_antisymm (le_of_not_gt fun hh => (h.1.mpr hh).false)
        (le_of_not_gt fun hh => (h.2.mpr hh).false)
      exact .inl (he ▸ hx)
    · obtain ⟨J, hj, hx⟩ := mem_iUnion₂.mp hx
      refine .inr (mem_iUnion₂.mpr ⟨J, hj, hU ⟨J, hj⟩ x y ?_ hx⟩)
      intro t ht
      exact hxy t (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨⟨J, hj⟩, Finset.mem_univ _, ht⟩))

/-- A mark gives a singleton and the gap immediately to its right.
The extra index denotes the initial gap, possibly the whole line. -/
private abbrev Index (T : Finset ℝ) := T ⊕ Option T

private def below (T : Finset ℝ) : Set ℝ := {x | ∀ t ∈ T, x < t}

private theorem below_min {T : Finset ℝ} (h : T.Nonempty) :
    below T = Iio (T.min' h) := by
  ext x
  exact ⟨fun hx => hx _ (T.min'_mem h), fun hx t ht => hx.trans_le (T.min'_le t ht)⟩

private theorem below_empty {T : Finset ℝ} (h : ¬ T.Nonempty) : below T = univ := by
  simp [below, Finset.not_nonempty_iff_eq_empty.mp h]

private def piece (T : Finset ℝ) : Index T → Set ℝ
  | .inl a => {a.val}
  | .inr none => below T
  | .inr (some a) => Ioi a.val ∩ below (T.filter (fun t => a.val < t))

private theorem gap_interval (T : Finset ℝ) (a : Option T) : OpenInterval (piece T (.inr a)) := by
  cases a with
  | none =>
    change OpenInterval (below T)
    by_cases h : T.Nonempty
    · rw [below_min h]
      exact .below _
    · rw [below_empty h]
      exact .whole
  | some a =>
    let U := T.filter (fun t => a.val < t)
    change OpenInterval (Ioi a.val ∩ below U)
    by_cases h : U.Nonempty
    · rw [below_min h, Ioi_inter_Iio]
      exact .bounded (Finset.mem_filter.mp (U.min'_mem h)).2
    · rw [below_empty h, inter_univ]
      exact .above _

private theorem same_piece {T : Finset ℝ} {i : Index T} {x y : ℝ}
    (hx : x ∈ piece T i) (hy : y ∈ piece T i) : Same T x y := by
  rcases i with a | (_ | a)
  · rw [show x = y from hx.trans hy.symm]
    exact fun _ _ => ⟨Iff.rfl, Iff.rfl⟩
  · intro t ht
    have h := hx t ht
    have g := hy t ht
    exact ⟨iff_of_true h g, iff_of_false h.not_gt g.not_gt⟩
  · intro t ht
    by_cases ha : a.val < t
    · have h := hx.2 t (Finset.mem_filter.mpr ⟨ht, ha⟩)
      have g := hy.2 t (Finset.mem_filter.mpr ⟨ht, ha⟩)
      exact ⟨iff_of_true h g, iff_of_false h.not_gt g.not_gt⟩
    · have h := (le_of_not_gt ha).trans_lt hx.1
      have g := (le_of_not_gt ha).trans_lt hy.1
      exact ⟨iff_of_false h.not_gt g.not_gt, iff_of_true h g⟩

private theorem piece_covers (T : Finset ℝ) (x : ℝ) : ∃ i, x ∈ piece T i := by
  by_cases hx : x ∈ T
  · exact ⟨.inl ⟨x, hx⟩, rfl⟩
  let U := T.filter (fun t => t < x)
  by_cases h : U.Nonempty
  · obtain ⟨ht, htx⟩ := Finset.mem_filter.mp (U.max'_mem h)
    refine ⟨.inr (some ⟨U.max' h, ht⟩), htx, ?_⟩
    intro s hs
    obtain ⟨hs, hts⟩ := Finset.mem_filter.mp hs
    rcases lt_trichotomy x s with hxs | rfl | hsx
    · exact hxs
    · exact (hx hs).elim
    · exact (hts.not_ge (U.le_max' s (Finset.mem_filter.mpr ⟨hs, hsx⟩))).elim
  · refine ⟨.inr none, fun s hs => ?_⟩
    rcases lt_trichotomy x s with hxs | rfl | hsx
    · exact hxs
    · exact (hx hs).elim
    · exact (h ⟨s, Finset.mem_filter.mpr ⟨hs, hsx⟩⟩).elim

private theorem gap_avoids {T : Finset ℝ} (a : Option T) {x : ℝ}
    (hx : x ∈ piece T (.inr a)) (ht : x ∈ T) : False := by
  cases a with
  | none => exact (hx x ht).false
  | some a => exact (hx.2 x (Finset.mem_filter.mpr ⟨ht, hx.1⟩)).false

private theorem piece_unique {T : Finset ℝ} {i j : Index T} {x : ℝ}
    (hx : x ∈ piece T i) (hy : x ∈ piece T j) : i = j := by
  rcases i with a | a <;> rcases j with b | b
  · exact congrArg Sum.inl (Subtype.ext (hx.symm.trans hy))
  · rw [show x = a.val from hx] at hy
    exact (gap_avoids b hy a.property).elim
  · rw [show x = b.val from hy] at hx
    exact (gap_avoids a hx b.property).elim
  · rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact ((hx _ b.property).not_gt hy.1).elim
    · exact ((hy _ a.property).not_gt hx.1).elim
    · rcases lt_trichotomy a.val b.val with hab | he | hba
      · exact ((hx.2 _ (Finset.mem_filter.mpr ⟨b.property, hab⟩)).not_gt hy.1).elim
      · rw [Subtype.ext he]
      · exact ((hy.2 _ (Finset.mem_filter.mpr ⟨a.property, hba⟩)).not_gt hx.1).elim

/-- View a subset of the line as a subset of the one-coordinate space. -/
def line (J : Set ℝ) : Set (RealSpace 1) := {x | x 0 ∈ J}

private theorem unfold_line (x : RealSpace 1) : (fun _ => x 0) = x := by
  funext i
  rw [Fin.eq_zero i]

private theorem connected_line {J : Set ℝ} (h : IsConnected J) : IsConnected (line J) := by
  let f : ℝ → RealSpace 1 := fun x _ => x
  have he : line J = f '' J := by
    ext x
    exact ⟨fun hx => ⟨x 0, hx, unfold_line x⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  rw [he]
  exact h.image f (continuous_pi fun _ => continuous_id).continuousOn

private def diffPoly (a : ℝ) : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0 - MvPolynomial.C a

private theorem diff_degree (a : ℝ) : (diffPoly a).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_sub_C_le _ _).trans (by simp)

private theorem point_cost (A : Assignment) (a : ℝ) : Cost A 1 (line {a}) 1 1 := by
  have he : line {a} = zeros (diffPoly a) := by ext; simp [line, zeros, diffPoly, sub_eq_zero]
  rw [he]
  exact (Cost.poly _).enlarge le_rfl (diff_degree a)

private theorem lower_cost (A : Assignment) (a : ℝ) : Cost A 1 (line (Ioi a)) 2 3 := by
  have h := Formula.positive_cost (A := A) (diffPoly a)
  have he : line (Ioi a) = {x | 0 < MvPolynomial.eval x (diffPoly a)} := by
    ext; simp [line, diffPoly]
  rw [he]
  exact h.enlarge le_rfl (Nat.add_le_add_right (diff_degree a) 2)

private theorem upper_cost (A : Assignment) (b : ℝ) : Cost A 1 (line (Iio b)) 2 3 := by
  have h := Formula.negative_cost (A := A) (diffPoly b)
  have he : line (Iio b) = {x | MvPolynomial.eval x (diffPoly b) < 0} := by
    ext; simp [line, diffPoly]
  rw [he]
  exact h.enlarge le_rfl (Nat.add_le_add_right (diff_degree b) 2)

private theorem point_eq (a : ℝ) :
    line {a} = sectionGraph (n := 0) univ (fun _ => a) := by
  ext; simp [line, sectionGraph]

private theorem constant_section (a : ℝ) : SectionOn (n := 0) univ (fun _ => a) := by
  refine ⟨continuousOn_const, ?_⟩
  rw [← point_eq]
  exact ⟨_, _, point_cost _ a⟩

private theorem band_cell (lo hi : Option ℝ) (h : ∀ a ∈ lo, ∀ b ∈ hi, a < b) :
    IsCell (band (n := 0) univ (lo.map fun a _ => a) (hi.map fun b _ => b)) := by
  apply IsCell.between .start
  · cases lo <;> simp [constant_section]
  · cases hi <;> simp [constant_section]
  · cases lo <;> cases hi <;> simp_all

private theorem interval_cell {J : Set ℝ} (h : OpenInterval J) :
    IsCell (line J) ∧ IsConnected (line J) ∧ ∀ A, Cost A 1 (line J) 2 6 := by
  cases h with
  | @bounded a b hab =>
    refine ⟨?_, connected_line (isConnected_Ioo hab), fun A => ?_⟩
    · simpa [line, band] using band_cell (some a) (some b) (by simpa using hab)
    · exact (lower_cost A a).inter (upper_cost A b)
  | above a =>
    refine ⟨?_, connected_line isConnected_Ioi, fun A => (lower_cost A a).enlarge le_rfl (by omega)⟩
    simpa [line, band] using band_cell (some a) none (by simp)
  | below b =>
    refine ⟨?_, connected_line isConnected_Iio, fun A => (upper_cost A b).enlarge le_rfl (by omega)⟩
    simpa [line, band] using band_cell none (some b) (by simp)
  | whole =>
    refine ⟨?_, connected_line isConnected_univ, fun A => ?_⟩
    · simpa [line, band] using band_cell none none (by simp)
    · have he : line univ = zeros (0 : MvPolynomial (Fin 1) ℝ) := by ext; simp [line, zeros]
      rw [he]
      exact (Cost.poly _).enlarge (by omega) (by simp)

private theorem piece_cell (T : Finset ℝ) (i : Index T) :
    IsCell (line (piece T i)) ∧ IsConnected (line (piece T i)) ∧
      ∀ A, Cost A 1 (line (piece T i)) 2 6 := by
  cases i with
  | inl a =>
    refine ⟨?_, connected_line isConnected_singleton,
      fun A => (point_cost A a).enlarge (by omega) (by omega)⟩
    rw [piece, point_eq]
    exact .graph .start (constant_section a)
  | inr i => exact interval_cell (gap_interval T i)

private theorem cylindrical {m : ℕ} (p : Fin m → Set (RealSpace 1))
    (hne : ∀ i, (p i).Nonempty) (hsep : ∀ i j, i ≠ j → Disjoint (p i) (p j))
    (k : ℕ) (h : k ≤ 1) (i j : Fin m) :
    front h '' p i = front h '' p j ∨ Disjoint (front h '' p i) (front h '' p j) := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · have he (l : Fin m) : front h '' p l = univ := by
      obtain ⟨x, hx⟩ := hne l
      exact eq_univ_of_forall (fun _ => ⟨x, hx, Subsingleton.elim _ _⟩)
    exact Or.inl ((he i).trans (he j).symm)
  · have he : front h = id := rfl
    rw [he, image_id, image_id]
    by_cases hij : i = j
    · exact Or.inl (congrArg p hij)
    · exact Or.inr (hsep i j hij)

/-- Compatible cylindrical cells for an arbitrary finite family on the
line. No definability of the inputs is assumed. Each output belongs
to the polynomial part of every sharp closure. -/
theorem cells_of_components {N M : ℕ} (S : Fin N → Set (RealSpace 1))
    (hS : ∀ i, b₀ (S i) ≤ M) :
    ∃ m ≤ 8*N*M+1, ∃ C : Decomposition S m, ∀ i A, Cost A 1 (C.part i) 2 6 := by
  classical
  choose U hsize hsame using fun i => marks (partition_of_components (hS i))
  let T := Finset.univ.biUnion U
  have ht : T.card ≤ N * (4*M) := calc
    _ ≤ ∑ i, (U i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin N, 4*M := Finset.sum_le_sum (fun i _ => hsize i)
    _ = N * (4*M) := by simp
  let m := Fintype.card (Index T)
  have hm : m ≤ 8*N*M+1 := calc
    _ = 2*T.card+1 := by simp [m, two_mul, add_assoc]
    _ ≤ 2*(N*(4*M))+1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 ht) 1
    _ = 8*N*M+1 := by rw [show (8 : ℕ) = 2*4 by decide]; ac_rfl
  let e : Fin m ≃ Index T := (Fintype.equivFin (Index T)).symm
  let p (i : Fin m) := line (piece T (e i))
  have hp (i : Fin m) : IsCell (p i) ∧ IsConnected (p i) ∧ ∀ A, Cost A 1 (p i) 2 6 :=
    piece_cell T (e i)
  have hcov (x : RealSpace 1) : ∃ i, x ∈ p i := by
    obtain ⟨j, hj⟩ := piece_covers T (x 0)
    refine ⟨e.symm j, ?_⟩
    simpa only [p, line, mem_ofPred_eq, e.apply_symm_apply] using hj
  have hsep (i j : Fin m) (hne : i ≠ j) : Disjoint (p i) (p j) :=
    Set.disjoint_left.mpr fun _ hx hy => hne (e.injective (piece_unique hx hy))
  have hcompat (i : Fin m) (j : Fin N) : p i ⊆ S j ∨ Disjoint (p i) (S j) := by
    by_cases hd : Disjoint (p i) (S j)
    · exact .inr hd
    obtain ⟨x, hx, hxs⟩ := Set.not_disjoint_iff.mp hd
    left
    intro y hy
    have hxy : Same (U j) (x 0) (y 0) := fun t ht =>
      same_piece hx hy t (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ht⟩)
    have hsx : x 0 ∈ trace (S j) := by simpa only [trace, mem_ofPred_eq, unfold_line] using hxs
    simpa only [trace, mem_ofPred_eq, unfold_line] using hsame j (x 0) (y 0) hxy hsx
  let C : Decomposition S m := ⟨p, fun i => (hp i).1, fun i => (hp i).2.1, hcov, hsep,
    cylindrical p (fun i => (hp i).2.1.1) hsep, hcompat⟩
  exact ⟨m, hm, C, fun i => (hp i).2.2⟩

private theorem scale (N D e : ℕ) : 8*N*(D+2)^e+1 ≤ (N+D+2)^(e+5) := by
  let L := N+D+2
  have hp : 1 ≤ L^(e+1) := Nat.one_le_pow _ _ (by dsimp [L]; omega)
  have h : N*(D+2)^e ≤ L^(e+1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by dsimp [L]; omega) e) (by dsimp [L]; omega)
  calc
    8*N*(D+2)^e+1 ≤ L^(e+1)*16 := by rw [mul_assoc]; omega
    _ ≤ L^(e+1)*L^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [L]; omega : 2 ≤ L) 4)
    _ = (N+D+2)^(e+5) := by rw [← pow_add]

/-- Dimension one of the sharp cell bounds, with constant format two. -/
theorem sharp_cells (hb : LNExpBound) :
    ∃ E : ℕ → ℕ, Primrec E ∧ Monotone E ∧
      ∀ N F D (S : Fin N → Set (RealSpace 1)), (∀ i, Cost (Atoms 0) 1 (S i) F D) →
        ∃ m ≤ (N+D+2)^E F, ∃ C : Decomposition S m,
          ∀ i, Cost (Atoms 0) 1 (C.part i) 2 ((D+2)^E F) := by
  obtain ⟨E, he, hm, h⟩ := hb
  refine ⟨fun F => E F + 5, Primrec.nat_add.comp he (.const _),
    fun _ _ hab => Nat.add_le_add_right (hm hab) 5, ?_⟩
  intro N F D S hs
  obtain ⟨m, hcount, C, hc⟩ := cells_of_components S (fun i => h 1 _ F D (hs i))
  have hd : 6 ≤ (D+2)^(E F+5) := calc
    6 ≤ 2^3 := by decide
    _ ≤ (D+2)^3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (D+2)^(E F+5) := Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨m, hcount.trans (scale N D (E F)), C, fun i => (hc i _).enlarge le_rfl hd⟩

end

end SharpLN.Unary
