module

public import SharpLN.SemialgebraicFibers

@[expose] public section

/-!
# Sign tests on arbitrary finite coordinate spaces

Affine substitutions preserve both the degree and the number
of tests. Intersecting two tested conditions adds their costs.
-/

namespace SharpLN.Ordinary

open Set MvPolynomial FiberDescent

noncomputable section

set_option autoImplicit false

variable {σ τ α β ι : Type*} {c : α → σ → ℝ} {X Y : Set α} {D T : ℕ}

theorem budget_mono (h : SignBudget c X D) (hle : D ≤ T) : SignBudget c X T := by
  obtain ⟨s,hn,hd,hs⟩ := h
  exact ⟨s, hn.trans hle, fun p hp => (hd p hp).trans hle, hs⟩

theorem budget_inter (h : SignBudget c X D) (h' : SignBudget c Y T) : SignBudget c (X ∩ Y) (D+T) := by
  classical
  obtain ⟨s,hn,hd,hs⟩ := h
  obtain ⟨t,hn',hd',ht⟩ := h'
  refine ⟨s ∪ t, (Finset.card_union_le _ _).trans (Nat.add_le_add hn hn'), ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hd p h).trans (Nat.le_add_right _ _)
    · exact (hd' p h).trans (Nat.le_add_left _ _)
  · intro x y hh
    exact and_congr (hs _ _ fun p hp => hh p (Finset.mem_union_left _ hp))
      (ht _ _ fun p hp => hh p (Finset.mem_union_right _ hp))

theorem budget_tests [Fintype ι] (p : ι → MvPolynomial σ ℝ) (hd : ∀ i, (p i).totalDegree ≤ D)
    (hs : ∀ x y, (∀ i, (0 < eval (c x) (p i) ↔ 0 < eval (c y) (p i)) ∧
      (eval (c x) (p i) = 0 ↔ eval (c y) (p i) = 0)) → (x ∈ X ↔ y ∈ X)) :
    SignBudget c X (Fintype.card ι + D) := by
  classical
  refine ⟨Finset.univ.image p, Finset.card_image_le.trans (Nat.le_add_right _ _), ?_, ?_⟩
  · intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact (hd i).trans (Nat.le_add_left _ _)
  · exact fun x y h => hs x y fun i => h _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem budget_zero [Fintype ι] (p : ι → MvPolynomial σ ℝ) (hd : ∀ i, (p i).totalDegree ≤ D) :
    SignBudget c {x | ∀ i, eval (c x) (p i) = 0} (Fintype.card ι + D) :=
  budget_tests p hd fun _ _ h => forall_congr' fun i => (h i).2

theorem degree_affine (p : MvPolynomial σ ℝ) (g : σ → MvPolynomial τ ℝ)
    (hd : ∀ i, (g i).totalDegree ≤ 1) : (p.eval₂ C g).totalDegree ≤ p.totalDegree := by
  classical
  rw [eval₂_eq]
  apply totalDegree_finsetSum_le
  intro d h
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree h))
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by
    simpa using Nat.mul_le_mul_left (d i) (hd i))

theorem budget_affine (h : SignBudget c X D) {f : β → α} {b : β → τ → ℝ}
    (g : σ → MvPolynomial τ ℝ) (hd : ∀ i, (g i).totalDegree ≤ 1)
    (he : ∀ y i, eval (b y) (g i) = c (f y) i) : SignBudget b (f ⁻¹' X) D := by
  classical
  let G (p : MvPolynomial σ ℝ) := p.eval₂ C g
  have hg (y : β) (p : MvPolynomial σ ℝ) : eval (b y) (G p) = eval (c (f y)) p := by
    have h' : (eval (b y)).comp C = RingHom.id ℝ := by ext r; simp
    unfold G
    rw [eval_eval₂, h', funext (he y), eval₂_id]
  obtain ⟨s,hn,hp,hs⟩ := h
  refine ⟨s.image G, Finset.card_image_le.trans hn, ?_, ?_⟩
  · intro q hq
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hq
    exact (degree_affine p g hd).trans (hp p hp')
  · intro x y hh
    refine hs _ _ fun p hp' => ?_
    simpa only [hg] using hh (G p) (Finset.mem_image.mpr ⟨p,hp',rfl⟩)

end
end SharpLN.Ordinary
