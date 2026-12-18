import Short.RankStep
import Short.Frozen

noncomputable section
open scoped Classical
namespace Short
open Flat

variable {B : Type} [Fintype B] [Nonempty B] {d : ℕ}
  {W : B → Stream d} {R : Type*} [CommRing R] [IsNoetherianRing R]
  (g : R →+* Hyperreal)

theorem rank_prefix (hs : Separated W) (hg : Bounded g) (k : B → ℕ) (n : ℕ) :
    rank W k g ≤ rank W (steps W k n) g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steps_succ]
    exact ih.trans (rank_step W _ g hs hg)

namespace Tail

variable (T : Tail W)

theorem active (n : ℕ) (r : Fin (d+1)) :
    T.sizeAt n ^ (r.val+1) * T.jets n (T.pick n) r =
      mix (T.jets (n+1) (T.pick n)) r := by
  simp only [jets, ix_pick]
  let b := largest W (T.atDepth n)
  have he : T.atDepth (n+1) b = T.atDepth n b + 1 := by
    rw [T.evolve]
    exact inc_self _ _
  change (W b).s (T.atDepth n b) ^ _ * (W b).jet (T.atDepth n b) r =
    mix ((W b).jet (T.atDepth (n+1) b)) r
  rw [he]
  exact (W b).next _ (T.peeled n b (T.chosen n)) r

theorem inactive (n : ℕ) (i : Fin T.h) (hi : i ≠ T.pick n) (r : Fin (d+1)) :
    T.jets n i r = T.jets (n+1) i r := by
  have hn : largest W (T.atDepth n) ≠ (T.ix i).val := by
    intro he
    exact hi (T.ix.injective (Subtype.ext (he.symm.trans (T.ix_pick n).symm)))
  unfold jets
  rw [T.evolve, advance, inc_other _ hn]

theorem bound [Algebra ℚ R] (hs : Separated W) (hg : Bounded g) :
    ∃ N, rank W (T.atDepth 0) g ≤ height (T.sizeAt N) g T.frozen := by
  have hdec : ∀ n, T.sizeAt (n+1) ≤ T.sizeAt n := by
    intro n; unfold sizeAt; rw [T.evolve]; exact scale_step _ _
  have hgap : ∀ n, Negl (T.sizeAt (n+1)) (T.sizeAt n)⁻¹ := by
    intro n; unfold sizeAt; rw [T.evolve]; exact scale_gap _ _ hs
  have hj : ∀ n i r, Mod (T.sizeAt n) (T.jets n i r) := by
    intro n i r
    let b := (T.ix i).val
    exact ((W b).mjet _ r).mono ((W b).two _) (le_scale W (T.atDepth n) b)
  have hn : ∀ n i, T.jets n i 0 ≠ 0 := fun n i =>
    (W _).first _ (T.peeled n _ (T.ix i).property)
  have hi : ∀ n i, Mod (T.sizeAt n) (T.jets n i 0)⁻¹ := by
    intro n i
    let b := (T.ix i).val
    exact ((W b).inv _ (T.peeled n b (T.ix i).property)).mono
      ((W b).two _) (le_scale W (T.atDepth n) b)
  obtain ⟨N,hN⟩ := Descent.recurrent_height T.pick T.every T.sizeAt
    (fun n => scale_two _ _) hdec hgap g T.frozen
    (fun n => hg.mod (scale_large W (T.atDepth n))) T.mod_frozen T.jets hj hn hi
    T.active T.inactive
  exact ⟨N,(T.rank_parts g).trans hN⟩

end Tail
end Short
