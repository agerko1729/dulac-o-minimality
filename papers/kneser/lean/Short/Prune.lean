import Short.State
import Short.Embeddings

noncomputable section
open scoped Classical
namespace Short
open Flat

variable {B : Type} {R : Type*} [CommRing R] {d : ℕ}

def prune (k : B → ℕ) (i : B) : Vars d k → Option (Vars d (inc k i))
  | .inl w => some (.inl w)
  | .inr (.inl b) => some (.inr (.inl b))
  | .inr (.inr b) => if h : i = b.val then none
      else some (.inr (.inr ⟨b.val, (inc_other k h).trans b.property⟩))

theorem prune_inj (k : B → ℕ) (i : B) : Function.Injective (prune (d := d) k i) := by
  rintro (u | (u | ⟨u,hu⟩)) (v | (v | ⟨v,hv⟩)) he
  all_goals simp only [prune] at he
  all_goals (try split at he) <;> (try split at he) <;> simp_all

-- The old evaluations with just the consumed centre omitted.
def before (W : B → Stream d) (k l : B → ℕ) : Vars d l → Hyperreal
  | .inl ⟨b,r⟩ => (W b).jet (k b) r
  | .inr (.inl b) => (W b).time
  | .inr (.inr b) => (W b.val).s 0

theorem rank_prune [Fintype B] [Nonempty B] [IsNoetherianRing R]
    (W : B → Stream d) (k : B → ℕ) (g : R →+* Hyperreal) :
    rank W k g ≤ height (scale W k) g
      (fun i : Option (Vars d (advance W k)) => i.elim (scale W k) (before W k (advance W k))) := by
  let b := largest W k
  apply height_embed _ _ (prune k b) (prune_inj k b)
  rintro (⟨u,r⟩ | (u | ⟨u,hu⟩))
  · rfl
  · rfl
  · by_cases he : b = u
    · subst u
      simp only [prune, dite_eq_left, values]
      exact congrArg (W b).s hu.symm
    · simp only [prune, dite_eq_right he, values]
      rfl

end Short
