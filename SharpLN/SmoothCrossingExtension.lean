module

public import SharpLN.SmoothCrossing

@[expose] public section

/-!
# Adding a block of transverse level cuts

Keep the old family unchanged. For each new polynomial
choose the level in its own prescribed infinite set.
-/

namespace SharpLN.SmoothSA.Patch

open Function Set Ordinary

noncomputable section

set_option autoImplicit false

variable {m d : ℕ} {ι τ : Type} {P : Patch m d} {f : ι → Pol m}

theorem Crossing.extend_one (h : P.Crossing f) : P.Crossing (Sum.elim f (fun _ : τ => 1)) := by
  intro x hx w
  obtain ⟨v,hv,hv'⟩ := h x hx (w ∘ Sum.inl)
  refine ⟨v,hv,?_⟩
  rintro (i | j) he
  · exact hv' i he
  · simp at he

theorem Crossing.extend_block [Fintype ι] [Fintype τ] {a : ℕ → ℕ} (h : P.Crossing f)
    (ha : SmoothCover a) (hq : QE) (p : τ → Pol m) (U : τ → Set ℝ) (hU : ∀ i, (U i).Infinite) :
    ∃ c : τ → ℝ, (∀ i, c i ∈ U i) ∧ P.Crossing (Sum.elim f (fun i => offset (p i) (c i))) := by
  classical
  let A : Finset (ι ⊕ τ) := Finset.univ.image Sum.inr
  have hi (i : ι) : Sum.inl i ∉ A := by simp [A]
  have hj (j : τ) : Sum.inr j ∈ A := by simp [A]
  let V : ι ⊕ τ → Set ℝ := Sum.elim (fun _ => ∅) U
  have hv (i) (he : i ∈ A) : (V i).Infinite := by
    cases i with
    | inl i => exact (hi i he).elim
    | inr j => exact hU j
  obtain ⟨g,hg,hg',hg''⟩ := (h.extend_one (τ := τ)).choose ha hq A (Sum.elim f p) V hv
  choose c hc he using fun j => hg' (Sum.inr j) (hj j)
  have he' : g = Sum.elim f (fun i => offset (p i) (c i)) := by
    funext i
    cases i with
    | inl i => exact hg'' _ (hi i)
    | inr j => exact he j
  exact ⟨c,hc,he' ▸ hg⟩

theorem Crossing.reindex_right {τ' : Type} {g : τ → Pol m} (h : P.Crossing (Sum.elim f g))
    (e : τ' ≃ τ) : P.Crossing (Sum.elim f (g ∘ e)) := by
  let h' := h.pullback ((Equiv.refl ι).sumCongr e).injective
  have he : Sum.elim f g ∘ ((Equiv.refl ι).sumCongr e) = Sum.elim f (g ∘ e) := by
    funext i
    cases i <;> rfl
  exact he ▸ h'

end
end SharpLN.SmoothSA.Patch
