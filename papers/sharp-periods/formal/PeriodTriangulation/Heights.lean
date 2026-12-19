module

public import PeriodTriangulation.Average
public import PeriodTriangulation.Levels

@[expose] public section

/-!
# Simplicial bands with coincident vertices

At each base vertex identify all equal heights.
An allowed set of vertices is contained between
two consecutive sections. It has the ordering
of the staircase subdivision of a prism.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open Set Cycles.Transport.Flags Cycles.Chains
open scoped Classical

variable {V : Type} [Fintype V] {k : ℕ}

structure Heights (V : Type) (k : ℕ) where
  val : ℕ → V → ℝ
  left : ∀ v, val 0 v = -1
  right : ∀ i, k < i → ∀ v, val i v = 1
  step : ∀ i v, val i v ≤ val (i+1) v

abbrev Node (V : Type) (k : ℕ) := V × Fin (k+2)

namespace Heights

variable (H : Heights V k)

omit [Fintype V] in
theorem mono (v : V) {i j : ℕ} (h : i ≤ j) : H.val i v ≤ H.val j v :=
  monotone_nat_of_le_succ (fun l => H.step l v) h

def key (v : V) (a : ℝ) : Fin (k+2) :=
  if h : ∃ i : Fin (k+2), H.val i v = a then h.choose else 0

def site (i : ℕ) (v : V) := H.key v (H.val i v)

def level (z : Node V k) := H.val z.2 z.1

omit [Fintype V] in
theorem at_site (v : V) (i : ℕ) : H.level (v,H.site i v) = H.val i v := by
  have he : ∃ j : Fin (k+2), H.val j v = H.val i v := by
    rcases le_or_gt i (k+1) with hi | hi
    · exact ⟨⟨i,by omega⟩,rfl⟩
    · exact ⟨⟨k+1,by omega⟩,(H.right (k+1) (by omega) v).trans (H.right _ (by omega) v).symm⟩
  unfold level site key
  rw [dite_eq_left he]
  exact he.choose_spec

omit [Fintype V] in
theorem site_iff (v : V) (i j : ℕ) : H.site i v = H.site j v ↔ H.val i v = H.val j v := by
  refine ⟨fun h => ?_,congrArg (H.key v)⟩
  rw [← H.at_site v i,← H.at_site v j,h]

variable {K : Set (Vector V)}

def sections (hK : K ⊆ std V) : Levels K k where
  val i x := average x.val (H.val i)
  left x := (average.eq (fun v _ => H.left v)).trans (average.unit (hK x.2) _)
  right i hi x := (average.eq (fun v _ => H.right i hi v)).trans (average.unit (hK x.2) _)
  step i x := average.le (hK x.2).1 (fun v _ => H.step i v)
  continuous i := (average.continuous (H.val i)).comp continuous_subtype_val

def order (v : V) := (Fintype.equivFin V v).val

def Pure (i : ℕ) (x : Vector (Node V k)) (v : V) := ∀ j, x (v,j) ≠ 0 → j = H.site i v

structure Band (i : ℕ) (x : Vector (Node V k)) : Prop where
  sites : ∀ v j, x (v,j) ≠ 0 → j = H.site i v ∨ j = H.site (i+1) v
  staircase : ∀ v w, order v < order w → H.Pure (i+1) x v ∨ H.Pure i x w

def complex (K : Set (Vector V)) : Set (Vector (Node V k)) :=
  {x | x ∈ std _ ∧ rowSum x ∈ K ∧ ∃ i ≤ k, H.Band i x}

variable {H} {x y : Vector (Node V k)} {i j : ℕ} {v : V}

theorem Pure.transfer (h : H.Pure i x v) (hs : support y ⊆ support x) : H.Pure i y v :=
  fun _ hj => h _ (support_transfer hs hj)

theorem Band.transfer (h : H.Band i x) (hs : support y ⊆ support x) : H.Band i y :=
  ⟨fun _ _ hj => h.sites _ _ (support_transfer hs hj),fun v w hv =>
    (h.staircase v w hv).imp (fun h' => h'.transfer hs) (fun h' => h'.transfer hs)⟩

theorem downward (h : Downward K) : Downward (H.complex K) := by
  rintro x ⟨hx,hx',i,hi,hb⟩ y hy hs
  exact ⟨hy,h _ hx' _ (rowSum.std_mem hy) (rowSum.support_sub hy.1 hx.1 hs),i,hi,hb.transfer hs⟩

theorem Band.edges (h : H.Band i x) (z : Node V k) (hz : x z ≠ 0) :
    H.level z ∈ Icc (H.val i z.1) (H.val (i+1) z.1) := by
  rcases z with ⟨v,j⟩
  rcases h.sites v j hz with rfl | rfl
  · rw [H.at_site]
    exact ⟨le_rfl,H.step i v⟩
  · rw [H.at_site]
    exact ⟨H.step i v,le_rfl⟩

theorem Band.key_value (h : H.Band i x) (z : Node V k) (hz : x z ≠ 0) :
    z.2 = H.key z.1 (H.level z) := by
  rcases z with ⟨v,j⟩
  rcases h.sites v j hz with rfl | rfl <;> rw [H.at_site] <;> rfl

theorem Band.interval (h : H.Band i x) (hx : 0 ≤ x) :
    average x H.level ∈ Icc (average (rowSum x) (H.val i)) (average (rowSum x) (H.val (i+1))) := by
  rw [rowSum.average_proj,rowSum.average_proj]
  exact ⟨average.le hx (fun z hz => (h.edges z hz).1),average.le hx (fun z hz => (h.edges z hz).2)⟩

theorem Band.section (h : H.Band i x) (hx : 0 ≤ x) (hj : j = i ∨ j = i+1) :
    average x H.level = average (rowSum x) (H.val j) ↔ ∀ z, x z ≠ 0 → H.level z = H.val j z.1 := by
  rw [rowSum.average_proj]
  rcases hj with rfl | rfl
  · have hh := average.eq_iff hx (fun z hz => (h.edges z hz).1)
    exact ⟨fun he z hz => (hh.mp he.symm z hz).symm,fun he => (hh.mpr (fun z hz => (he z hz).symm)).symm⟩
  · exact average.eq_iff hx (fun z hz => (h.edges z hz).2)

theorem Band.section_same (h : H.Band i x) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : support x = support y)
    (hj : j = i ∨ j = i+1) :
    average x H.level = average (rowSum x) (H.val j) ↔
      average y H.level = average (rowSum y) (H.val j) := by
  rw [h.section hx hj,(h.transfer hs.symm.subset).section hy hj]
  simp_rw [support_same hs]

end Heights


end SharpPeriods.Triangulating
