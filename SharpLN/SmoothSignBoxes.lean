module

public import SharpLN.SmoothSemialgebraic

@[expose] public section

/-!
# Replacing exact zeros by small bands

Fix a lower bound on the nonzero tests. On a compact
set every open condition containing an exact sign
pattern continues to hold for sufficiently small
bands around the zero tests.
-/

namespace SharpLN.SmoothSA.Bands

open Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {X ι : Type} [TopologicalSpace X] [T2Space X] {K : Set X} {f : ι → X → ℝ}

inductive Sign where
  | positive
  | negative
  | zero
  deriving DecidableEq

instance : Fintype Sign := ⟨{.positive, .negative, .zero},by intro x; cases x <;> simp⟩

def zone (s : Sign) : Set ℝ :=
  match s with
  | .positive => Ioi 0
  | .negative => Iio 0
  | .zero => {0}

def band (s : Sign) (a b : ℝ) : Set ℝ :=
  match s with
  | .positive => Ici a
  | .negative => Iic (-a)
  | .zero => Icc (-b) b

theorem band_closed (s : Sign) (a b : ℝ) : IsClosed (band s a b) := by
  cases s
  · exact isClosed_Ici
  · exact isClosed_Iic
  · exact isClosed_Icc

theorem band_mono (s : Sign) (a : ℝ) : Monotone (band s a) := by
  intro b c h
  cases s
  · exact Subset.rfl
  · exact Subset.rfl
  · exact Icc_subset_Icc (neg_le_neg h) h

theorem all_band {a u : ℝ} (ha : 0 < a) (s : Sign) (h : ∀ b > 0, u ∈ band s a b) : u ∈ zone s := by
  cases s
  · exact ha.trans_le (h 1 one_pos)
  · exact (show u ≤ -a from h 1 one_pos).trans_lt (neg_lt_zero.mpr ha)
  · change u = 0
    by_contra hn
    have hp := abs_pos.mpr hn
    have hh := abs_le.mpr (h (|u| / 2) (half_pos hp))
    linarith

def region (f : ι → X → ℝ) (s : ι → Sign) := {x | ∀ i, f i x ∈ zone (s i)}

def box (f : ι → X → ℝ) (s : ι → Sign) (a b : ℝ) := {x | ∀ i, f i x ∈ band (s i) a b}

omit [T2Space X] in
theorem box_closed (hf : ∀ i, Continuous (f i)) (s : ι → Sign) (a b : ℝ) : IsClosed (box f s a b) := by
  rw [box,ofPred_forall]
  exact isClosed_iInter fun i => (band_closed _ _ _).preimage (hf i)

omit [TopologicalSpace X] [T2Space X] in
theorem box_mono (f : ι → X → ℝ) (s : ι → Sign) (a : ℝ) : Monotone (box f s a) :=
  fun _ _ h _ hx i => band_mono _ _ h (hx i)

theorem compact_band (hK : IsCompact K) (hf : ∀ i, Continuous (f i)) {U : Set X} (ho : IsOpen U)
    {s : ι → Sign} (hs : K ∩ region f s ⊆ U) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ b in 𝓝 0, K ∩ box f s a b ⊆ U := by
  let A := {b : ℝ // 0 < b}
  let B (b : A) := K ∩ box f s a b.val
  have h (b : A) : IsCompact (B b) := hK.inter_right (box_closed hf s a b.val)
  have : Nonempty A := ⟨⟨1,one_pos⟩⟩
  have hd : Directed (· ⊇ ·) B := by
    intro b c
    exact ⟨⟨min b.val c.val,lt_min b.prop c.prop⟩,
      inter_subset_inter_right _ (box_mono f s a (min_le_left _ _)),
      inter_subset_inter_right _ (box_mono f s a (min_le_right _ _))⟩
  have hh : (⋂ b, B b) ⊆ U := by
    intro x hx
    have he (b : A) := mem_iInter.mp hx b
    exact hs ⟨(he ⟨1,one_pos⟩).1,fun i => all_band ha _ fun b hb => (he ⟨b,hb⟩).2 i⟩
  obtain ⟨b,hb⟩ := exists_subset_nhds_of_isCompact' hd h (fun t => (h t).isClosed)
    (mem_nhdsSet_iff_exists.mpr ⟨U,ho,hh,Subset.rfl⟩)
  filter_upwards [gt_mem_nhds b.prop] with t ht
  exact (inter_subset_inter_right K (box_mono f s a ht.le)).trans hb

theorem scales [Finite ι] (hK : IsCompact K) (hf : ∀ i, Continuous (f i))
    (U : (ι → Sign) → Set X) (ho : ∀ s, IsOpen (U s)) (hs : ∀ s, K ∩ region f s ⊆ U s) :
    ∃ t : ℕ → ℝ, ∀ n, 0 < t n ∧ 2*t (n+1) < t n ∧ ∀ s, K ∩ box f s (t n) (2*t (n+1)) ⊆ U s := by
  let A := {b : ℝ // 0 < b}
  have h (a : A) : ∃ b : A, 2*b.val < a.val ∧ ∀ s, K ∩ box f s a.val (2*b.val) ⊆ U s := by
    have hh := eventually_all.mpr fun s => compact_band hK hf (ho s) (hs s) a.prop
    have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < a.val ∧ ∀ s, K ∩ box f s a.val x ⊆ U s :=
      eventually_mem_nhdsWithin.and (((gt_mem_nhds a.prop).and hh).filter_mono nhdsWithin_le_nhds)
    obtain ⟨b,hb,hb'⟩ := he.exists
    exact ⟨⟨b/2,half_pos hb⟩,by simpa only [show 2*(b/2)=b by ring] using hb'⟩
  choose g hg using h
  let t := fun n => g^[n] (⟨1,one_pos⟩ : A)
  have he (n : ℕ) : t (n+1) = g (t n) := Function.iterate_succ_apply' _ _ _
  exact ⟨fun n => (t n).val,fun n => ⟨(t n).prop,by simpa only [he] using hg (t n)⟩⟩

end
end SharpLN.SmoothSA.Bands
