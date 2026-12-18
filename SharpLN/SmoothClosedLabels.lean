module

public import SharpLN.SmoothSignGap

@[expose] public section

/-!
# Weak signs of affine functions

In a nonempty region cut out by weak linear inequalities
one can choose a point where every inequality that can
be strict is strict. The proof takes successive midpoints
in the ambient vector space of test values.
-/

namespace SharpLN.SmoothSA.Bands

open Set Function

noncomputable section

set_option autoImplicit false

variable {X ι : Type} (f : ι → X → ℝ) (neg : ι → Prop) [DecidablePred neg]

def accepts (x : X) := ∀ i, if neg i then f i x ≤ 0 else 0 ≤ f i x

theorem closed_center [Fintype ι] (mid : X → X → X)
    (hm : ∀ i x y, f i (mid x y) = (f i x + f i y)/2) (h : ∃ x, accepts f neg x) :
    ∃ x, ∀ y, accepts f neg y → agree f x y := by
  classical
  have he {x y : X} (hx : accepts f neg x) (hy : accepts f neg y) : accepts f neg (mid x y) := by
    intro i
    have h₁ := hx i
    have h₂ := hy i
    rw [hm]
    by_cases hi : neg i <;> simp only [hi,↓reduceIte] at h₁ h₂ ⊢ <;> linarith
  have hz {x y : X} (hx : accepts f neg x) (hy : accepts f neg y) (i : ι)
      (ht : f i (mid x y) = 0) : f i x = 0 ∧ f i y = 0 := by
    have h₁ := hx i
    have h₂ := hy i
    rw [hm] at ht
    by_cases hi : neg i <;> simp only [hi,↓reduceIte] at h₁ h₂ <;> constructor <;> linarith
  have hh (s : Finset ι) : ∃ x, accepts f neg x ∧
      ∀ i ∈ s, f i x = 0 → ∀ y, accepts f neg y → f i y = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using h
    | @insert i s _ ih =>
      obtain ⟨x,hx,hx'⟩ := ih
      by_cases hi : ∀ y, accepts f neg y → f i y = 0
      · exact ⟨x,hx,by simpa using And.intro (fun _ : f i x = 0 => hi) hx'⟩
      · push Not at hi
        obtain ⟨y,hy,hy'⟩ := hi
        refine ⟨mid x y,he hx hy,fun j hj ht => ?_⟩
        obtain ⟨h₁,h₂⟩ := hz hx hy j ht
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact (hy' h₂).elim
        · exact hx' j hj' h₁
  obtain ⟨x,hx,hx'⟩ := hh Finset.univ
  refine ⟨x,fun y hy i => ?_⟩
  by_cases hi : f i x = 0
  · simp [weak,hi,hx' i (Finset.mem_univ _) hi y hy]
  have h₁ := hx i
  have h₂ := hy i
  by_cases hg : neg i <;> simp only [hg,↓reduceIte] at h₁ h₂ <;> unfold weak <;> grind

variable [Fintype ι]

theorem closed_gap {t : ℕ → ℝ} (ht : ∀ n, 0 < t n ∧ 2*t (n+1) < t n)
    (c : Levels ι → ℝ) (hc : ∀ i, c i ∈ permitted t i) (N : Levels ι → Prop) [DecidablePred N] :
    ∃ n, ∃ s, ∀ y, accepts (shifted f c) N y → y ∈ box f s (t n) (2*t (n+1)) := by
  let F := fun (i : ι) (x : ι → ℝ) => x i
  let mid := fun (x y : ι → ℝ) i => (x i + y i)/2
  have hm (i x y) : shifted F c i (mid x y) = (shifted F c i x + shifted F c i y)/2 := by
    unfold shifted F mid
    ring
  by_cases h : ∃ x, accepts (shifted F c) N x
  · obtain ⟨x,hx⟩ := closed_center _ _ mid hm h
    obtain ⟨n,_,s,hs⟩ := gap_box ht F c hc x
    exact ⟨n,s,fun y hy => hs (fun i => f i y) (hx _ hy)⟩
  · exact ⟨0,fun _ => .zero,fun y hy => (h ⟨fun i => f i y,hy⟩).elim⟩

end
end SharpLN.SmoothSA.Bands
