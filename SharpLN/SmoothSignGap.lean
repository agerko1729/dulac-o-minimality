module

public import SharpLN.SmoothSignBoxes

@[expose] public section

/-!
# An unused gap between test levels

There are more gaps than tests. On each weak sign
condition of the level cuts one gap separates all
small tests from all large tests. The number of
added cuts is quadratic in the number of tests.
-/

namespace SharpLN.SmoothSA.Bands

open Set Function

noncomputable section

set_option autoImplicit false

variable {ι X : Type} [Fintype ι]

private theorem gap (s : ℕ → Finset ι) (h : ∀ n, s (n+1) ⊆ s n) :
    ∃ n ≤ Fintype.card ι, s n = s (n+1) := by
  by_contra! hn
  have hl (n) (hc : n ≤ Fintype.card ι) : (s (n+1)).card < (s n).card :=
    Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨h n,(hn n hc).symm⟩)
  have hb (n) (hc : n ≤ Fintype.card ι + 1) : n + (s n).card ≤ Fintype.card ι := by
    induction n with
    | zero => simpa using Finset.card_le_univ (s 0)
    | succ n ih =>
      have := ih (by omega)
      have := hl n (by omega)
      omega
  have := hb _ le_rfl
  omega

def weak (x y : ℝ) : Prop := (x ≤ 0 → y ≤ 0) ∧ (0 ≤ x → 0 ≤ y)

def agree {κ : Type} (f : κ → X → ℝ) (x y : X) : Prop := ∀ i, weak (f i x) (f i y)

abbrev Levels (ι : Type) [Fintype ι] := ι × Fin (Fintype.card ι+2) × Bool

def permitted (t : ℕ → ℝ) (i : Levels ι) : Set ℝ :=
  if i.2.2 then Ioo (t i.2.1.val) (2*t i.2.1.val) else Ioo (-(2*t i.2.1.val)) (-t i.2.1.val)

theorem permitted_infinite (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (i : Levels ι) :
    (permitted t i).Infinite := by
  have := ht i.2.1.val
  unfold permitted
  split <;> exact Ioo_infinite (by linarith)

def shifted (f : ι → X → ℝ) (c : Levels ι → ℝ) (i : Levels ι) (x : X) := f i.1 x - c i

theorem gap_box {t : ℕ → ℝ} (ht : ∀ n, 0 < t n ∧ 2*t (n+1) < t n)
    (f : ι → X → ℝ) (c : Levels ι → ℝ) (hc : ∀ i, c i ∈ permitted t i) (x : X) :
    ∃ n ≤ Fintype.card ι, ∃ s, ∀ y, agree (shifted f c) x y → y ∈ box f s (t n) (2*t (n+1)) := by
  classical
  let r := Fintype.card ι+1
  let u (n : ℕ) : Fin (Fintype.card ι+2) := ⟨min n r,by unfold r; omega⟩
  let l (n : ℕ) (i : ι) := c (i,u n,false)
  let h (n : ℕ) (i : ι) := c (i,u n,true)
  have hl (n : ℕ) (hn : n ≤ r) (i : ι) : -(2*t n) < l n i ∧ l n i < -t n := by
    simpa [l,u,permitted,min_eq_left hn] using hc (i,u n,false)
  have hh (n : ℕ) (hn : n ≤ r) (i : ι) : t n < h n i ∧ h n i < 2*t n := by
    simpa [h,u,permitted,min_eq_left hn] using hc (i,u n,true)
  let A (n : ℕ) := Finset.univ.filter fun i => f i x ∈ Icc (l n i) (h n i)
  have hA (n : ℕ) (i : ι) : i ∈ A n ↔ l n i ≤ f i x ∧ f i x ≤ h n i := by simp [A]
  have hm (n : ℕ) : A (n+1) ⊆ A n := by
    by_cases hn : n+1 ≤ r
    · intro i hi
      rw [hA] at hi ⊢
      have h₁ := hl n (by omega) i
      have h₂ := hl (n+1) hn i
      have h₃ := hh n (by omega) i
      have h₄ := hh (n+1) hn i
      have h₅ := (ht n).2
      constructor <;> linarith
    · have he : u (n+1) = u n := Fin.ext (by dsimp [u]; omega)
      simp [A,l,h,he]
  obtain ⟨n,hn,he⟩ := gap A hm
  have hr : n+1 ≤ r := by unfold r; omega
  let s (i : ι) : Sign := if i ∈ A n then .zero else if f i x < l n i then .negative else .positive
  refine ⟨n,hn,s,fun y hy i => ?_⟩
  have h₁ (n) : weak (f i x - l n i) (f i y - l n i) := hy (i,u n,false)
  have h₂ (n) : weak (f i x - h n i) (f i y - h n i) := hy (i,u n,true)
  by_cases hi : i ∈ A n
  · simp only [s,hi,↓reduceIte,band,mem_Icc]
    have ha := (hA _ i).mp (he ▸ hi)
    have hb := (h₁ (n+1)).2 (sub_nonneg.mpr ha.1)
    have hc' := (h₂ (n+1)).1 (sub_nonpos.mpr ha.2)
    have hd := (hl (n+1) hr i).1
    have hg := (hh (n+1) hr i).2
    constructor <;> linarith
  · by_cases hj : f i x < l n i
    · simp only [s,hi,hj,↓reduceIte,band,mem_Iic]
      exact (sub_nonpos.mp ((h₁ n).1 (sub_nonpos.mpr hj.le))).trans (hl n (by omega) i).2.le
    · simp only [s,hi,hj,↓reduceIte,band,mem_Ici]
      have he' : h n i < f i x := lt_of_not_ge fun h' => hi ((hA _ i).mpr ⟨le_of_not_gt hj,h'⟩)
      exact (hh n (by omega) i).1.le.trans (sub_nonneg.mp ((h₂ n).2 (sub_nonneg.mpr he'.le)))

end
end SharpLN.SmoothSA.Bands
