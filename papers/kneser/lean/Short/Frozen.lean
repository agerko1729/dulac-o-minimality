import Short.Schedule
import Short.Embeddings
import Short.DescentCoordinates

/-! Regroup the stationary representatives and the times of the recurring
representatives as coefficients. -/
noncomputable section
open scoped Classical
namespace Short.Tail
open Flat

variable {B : Type} [Fintype B] [Nonempty B] {d : ℕ}
  {W : B → Stream d} (T : Tail W)

def coldW : T.Cold → Stream d := fun b => W b.val
def coldK : T.Cold → ℕ := fun b => T.atDepth 0 b.val
def times : Fin T.h → Hyperreal := fun i => (W (T.ix i).val).time
def jets (n : ℕ) (i : Fin T.h) := (W (T.ix i).val).jet (T.atDepth n (T.ix i).val)
def sizeAt (n : ℕ) := scale W (T.atDepth n)

abbrev Frozen := Fin T.h ⊕ Vars d T.coldK
abbrev Parts := Descent.Coord T.h d ⊕ T.Frozen
def frozen : T.Frozen → Hyperreal := Sum.elim T.times (values T.coldW T.coldK)
def parts : T.Parts → Hyperreal := Sum.elim (Descent.coord (T.jets 0)) T.frozen

def collect : T.Parts → Vars d (T.atDepth 0)
  | .inl ⟨i,r⟩ => .inl ⟨(T.ix i).val,r⟩
  | .inr (.inl i) => .inr (.inl (T.ix i).val)
  | .inr (.inr (.inl ⟨i,r⟩)) => .inl ⟨i.val,r⟩
  | .inr (.inr (.inr (.inl i))) => .inr (.inl i.val)
  | .inr (.inr (.inr (.inr i))) => .inr (.inr ⟨i.val.val,i.property⟩)

theorem collect_val (i : T.Parts) : T.parts i = values W (T.atDepth 0) (T.collect i) := by
  rcases i with ⟨i,r⟩ | (i | (⟨i,r⟩ | (i | i))) <;> rfl

theorem collect_surj : Function.Surjective T.collect := by
  rintro (⟨b,r⟩ | (b | ⟨b,hb⟩))
  · by_cases h : T.hot b
    · exact ⟨.inl ⟨T.ix.symm ⟨b,h⟩,r⟩, by simp [collect]⟩
    · exact ⟨.inr (.inr (.inl ⟨⟨b,h⟩,r⟩)), rfl⟩
  · by_cases h : T.hot b
    · exact ⟨.inr (.inl (T.ix.symm ⟨b,h⟩)), by simp [collect]⟩
    · exact ⟨.inr (.inr (.inr (.inl ⟨b,h⟩))), rfl⟩
  · have h : ¬ T.hot b := fun hc => T.peeled 0 b hc hb
    exact ⟨.inr (.inr (.inr (.inr ⟨⟨b,h⟩, hb⟩))), rfl⟩

theorem rank_parts {R : Type*} [CommRing R] [IsNoetherianRing R] (g : R →+* Hyperreal) :
    rank W (T.atDepth 0) g ≤ height (T.sizeAt 0) g T.parts := by
  choose f hf using T.collect_surj
  have hi : Function.Injective f := Function.LeftInverse.injective hf
  exact height_embed _ _ f hi _ _ (fun i => by rw [T.collect_val, hf])

theorem cold_le (n : ℕ) (b : T.Cold) : (T.coldW b).s (T.coldK b) ≤ T.sizeAt n := by
  unfold coldW coldK
  rw [← T.steady b n]
  exact le_scale W (T.atDepth n) b.val

theorem mod_times (n : ℕ) (i : Fin T.h) : Mod (T.sizeAt n) (T.times i) :=
  let b := (T.ix i).val
  ((W b).mtime _).mono ((W b).two _) (le_scale W (T.atDepth n) b)

theorem mod_frozen (n : ℕ) (r : T.Frozen) : Mod (T.sizeAt n) (T.frozen r) := by
  rcases r with i | v
  · exact T.mod_times n i
  · exact mod_values _ _ (T.cold_le n) v

end Short.Tail
