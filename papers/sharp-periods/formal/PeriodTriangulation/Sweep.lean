module

public import PeriodTriangulation.Recover

@[expose] public section

/-!
# Filling a subdivided prism

Move the barycentric mass from the lower to the upper
site one row at a time. The resulting path stays
in the complex and covers every intermediate height.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open Set Cycles.Transport.Flags Cycles.Chains
open scoped Classical

namespace Heights

variable {V : Type} [Fintype V] {k : ℕ} (H : Heights V k) (i : ℕ) (y : Vector V) (t : ℝ)

def rise (v : V) (s : ℝ) := min 1 (max 0 (s-(order v : ℝ)))

theorem rise_mem (v : V) (s : ℝ) : rise v s ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem rise_left {v : V} {s : ℝ} (h : s ≤ order v) : rise v s = 0 := by
  rw [rise,max_eq_left (sub_nonpos.mpr h),min_eq_right zero_le_one]

theorem rise_right {v : V} {s : ℝ} (h : (order v : ℝ)+1 ≤ s) : rise v s = 1 := by
  unfold rise
  exact min_eq_left (le_trans (by linarith) (le_max_right _ _))

def sweep (z : Node V k) :=
  (if z.2 = H.site i z.1 then (1-rise z.1 t)*y z.1 else 0) +
  (if z.2 = H.site (i+1) z.1 then rise z.1 t*y z.1 else 0)

theorem sweep_nonneg (hy : 0 ≤ y) : 0 ≤ H.sweep i y t := by
  intro z
  have hh := rise_mem z.1 t
  apply add_nonneg <;> split
  · exact mul_nonneg (sub_nonneg.mpr hh.2) (hy _)
  · exact le_rfl
  · exact mul_nonneg hh.1 (hy _)
  · exact le_rfl

theorem sweep_continuous : Continuous (H.sweep i y) := by
  apply continuous_pi
  intro z
  unfold sweep rise
  split_ifs <;> fun_prop

theorem sweep_row : rowSum (H.sweep i y t) = y := by
  funext v
  simp [rowSum,sweep,Finset.sum_add_distrib,sub_mul]

theorem sweep_left {v : V} (h : t ≤ order v) : H.Pure i (H.sweep i y t) v := by
  intro j hj
  by_contra! he
  exact hj (by simp [sweep,rise_left h,he])

theorem sweep_right {v : V} (h : (order v : ℝ)+1 ≤ t) : H.Pure (i+1) (H.sweep i y t) v := by
  intro j hj
  by_contra! he
  exact hj (by simp [sweep,rise_right h,he])

theorem sweep_band : H.Band i (H.sweep i y t) := by
  constructor
  · intro v j hj
    by_contra! he
    exact hj (by simp [sweep,he.1,he.2])
  · intro v w hv
    rcases le_total t (order w : ℝ) with h | h
    · exact Or.inr (H.sweep_left i y t h)
    · have he : (order v : ℝ)+1 ≤ (order w : ℝ) := by exact_mod_cast hv
      exact Or.inl (H.sweep_right i y t (he.trans h))

theorem sweep_first : average (H.sweep i y 0) H.level = average y (H.val i) := by
  rw [total]
  apply Finset.sum_congr rfl
  intro v _
  rw [(H.sweep_left i y 0 (Nat.cast_nonneg (order v))).eq_moment,sweep_row]

theorem sweep_last : average (H.sweep i y (Fintype.card V)) H.level = average y (H.val (i+1)) := by
  rw [total]
  apply Finset.sum_congr rfl
  intro v _
  have h : order v+1 ≤ Fintype.card V := (Fintype.equivFin V v).isLt
  have h' : (order v : ℝ)+1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast h
  rw [(H.sweep_right i y _ h').eq_moment,sweep_row]

theorem cover_band (hy : y ∈ std V)
    (ht : t ∈ Icc (average y (H.val i)) (average y (H.val (i+1)))) :
    ∃ z ∈ std (Node V k), H.Band i z ∧ rowSum z = y ∧ average z H.level = t := by
  let f : ℝ → ℝ := fun s => average (H.sweep i y s) H.level
  have hf : Continuous f := (average.continuous _).comp (H.sweep_continuous i y)
  have ht' : t ∈ Icc (f 0) (f (Fintype.card V)) := by simpa only [f,sweep_first,sweep_last] using ht
  obtain ⟨s,_,he⟩ := intermediate_value_Icc (Nat.cast_nonneg _) hf.continuousOn ht'
  exact ⟨_,rowSum.lift_mem (H.sweep_nonneg i y s hy.1) (by rwa [sweep_row]),
    H.sweep_band i y s,H.sweep_row i y s,he⟩

variable {K : Set (Vector V)} (hK : K ⊆ std V)

def projection (x : H.complex K) : K × line := by
  have he : average x.val H.level ∈ line := by
    obtain ⟨j,_,hj⟩ := x.2.2.2
    exact (H.sections hK).layer_sub j ⟨_,x.2.2.1⟩ (hj.interval x.2.1.1)
  exact (⟨rowSum x.val,x.2.2.1⟩,⟨average x.val H.level,he⟩)

theorem projection_continuous : Continuous (H.projection hK) :=
  ((rowSum.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
    (((average.continuous H.level).comp continuous_subtype_val).subtype_mk _)

theorem projection_bijective : Function.Bijective (H.projection hK) := by
  constructor
  · intro x y h
    exact Subtype.ext (injective x.2 y.2 (congrArg (fun z => z.1.val) h) (congrArg (fun z => z.2.val) h))
  · rintro ⟨y,t⟩
    obtain ⟨j,hj,ht⟩ := (H.sections hK).layer_exists y t.2
    obtain ⟨z,hz,hb,hr,he⟩ := H.cover_band j y.val t.val (hK y.2) ht
    exact ⟨⟨z,hz,hr.symm ▸ y.2,j,hj,hb⟩,Prod.ext (Subtype.ext hr) (Subtype.ext he)⟩

def prism (h : Downward K) : ↥(H.complex K) ≃ₜ K × line := by
  letI : CompactSpace (H.complex K) := isCompact_iff_compactSpace.mp (compact_downward (downward h) (fun _ hx => hx.1))
  let e := Equiv.ofBijective (H.projection hK) (H.projection_bijective hK)
  exact Continuous.homeoOfEquivCompactToT2 (f := e) (H.projection_continuous hK)

end Heights


end SharpPeriods.Triangulating
