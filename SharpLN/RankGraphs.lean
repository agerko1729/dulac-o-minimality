module

public import SharpLN.SheetSelection
public import SharpLN.VerticalLabelCosts

@[expose] public section

/-!
# Definability of a section by rank (§9.3)

Successively delete the lowest remaining point in each
finite fiber. This gives qualitative definability. For
the effective costs use connected-component selection on
one input, which avoids charging for the rank.
-/

namespace SharpLN.Presentation

open LN Filtration Set HeightTest

set_option autoImplicit false

noncomputable section

variable {n k : ℕ} {B : Set (RealSpace n)} {W : Set (RealSpace (n+1))}
variable {f : Fin k → RealSpace n → ℝ}

def dropMin (W : Set (RealSpace (n+1))) : Set (RealSpace (n+1)) :=
  {z | z ∈ W ∧ ∃ t, t < z (Fin.last n) ∧ Fin.snoc (Fin.init z) t ∈ W}

private theorem dropMin_definable (h : Definable W) : Definable (dropMin W) := by
  obtain ⟨F,D,h⟩ := h
  let p : Fin (n+1) → Formula.Arg (n+1+1) :=
    Fin.snoc (fun i => .inl i.castSucc.castSucc) (.inl (Fin.last _))
  have hp (z) (t : ℝ) : Formula.args p (Fin.snoc z t) = Fin.snoc (Fin.init z) t := by
    refine funext (Fin.lastCases ?_ (fun i => ?_)) <;> simp [Formula.args, p, Fin.init]
  let i := Fin.last (n+1)
  let j := (Fin.last n).castSucc
  have he : dropMin W = W ∩ Formula.existsLast (less i j ∩ Formula.args p ⁻¹' W) := by
    ext y; simp [dropMin,Formula.existsLast,less,hp,i,j]
  rw [he]
  have hh := h.inter (Formula.existsLast_cost ((less_cost i j).inter
    (Formula.pullback h (lnExp_arity h) p)))
  exact ⟨_,_,hh⟩

def rankTail (W : Set (RealSpace (n+1))) : ℕ → Set (RealSpace (n+1))
  | 0 => W
  | m+1 => dropMin (rankTail W m)

private theorem rankTail_definable (h : Definable W) (m : ℕ) : Definable (rankTail W m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact dropMin_definable ih

theorem mem_rankTail (h : ∀ x ∈ B, StrictMono (fun i => f i x)) (m : ℕ)
    (z : RealSpace (n+1)) :
    z ∈ rankTail (walls B f) m ↔ ∃ i : Fin k, m ≤ i.val ∧ z ∈ sectionGraph B (f i) := by
  induction m generalizing z with
  | zero => simp [rankTail, walls]
  | succ m ih =>
    simp only [rankTail, dropMin, mem_ofPred_eq, ih]
    constructor
    · rintro ⟨⟨i,_,hi⟩,t,ht,j,hj,hj'⟩
      have he : t = f j (Fin.init z) := by simpa using hj'.2
      have ht' : j < i := (h _ hi.1).lt_iff_lt.mp (he ▸ hi.2 ▸ ht)
      exact ⟨i,by omega,hi⟩
    · rintro ⟨i,hi,hi'⟩
      let j : Fin k := ⟨m,by omega⟩
      have hij : j < i := hi
      have ht : f j (Fin.init z) < z (Fin.last n) := by rw [hi'.2]; exact h _ hi'.1 hij
      exact ⟨⟨i,by omega,hi'⟩,_,ht,j,le_rfl,by simp [sectionGraph,hi'.1]⟩

/-- Qualitative definability does not require prior
definability of connected components. -/
theorem wall_definable (hw : Definable (walls B f))
    (h : ∀ x ∈ B, StrictMono (fun i => f i x)) (i : Fin k) :
    Definable (sectionGraph B (f i)) := by
  have he : sectionGraph B (f i) = rankTail (walls B f) i.val ∩
      (rankTail (walls B f) (i.val+1))ᶜ := by
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_rankTail h]
    constructor
    · intro hi
      refine ⟨⟨i,le_rfl,hi⟩,?_⟩
      rintro ⟨j,hj,hj'⟩
      have he := (h _ hi.1).injective (hi.2.symm.trans hj'.2)
      omega
    · rintro ⟨⟨j,hj,hj'⟩,hh⟩
      have ht : ¬i.val+1 ≤ j.val := fun hv => hh ⟨j,hv,hj'⟩
      have he : j = i := Fin.ext (by omega)
      exact he ▸ hj'
  rw [he]
  obtain ⟨_,_,h₁⟩ := rankTail_definable hw i.val
  obtain ⟨_,_,h₂⟩ := rankTail_definable hw (i.val+1)
  exact ⟨_,_,h₁.inter h₂.compl⟩

end

end SharpLN.Presentation
