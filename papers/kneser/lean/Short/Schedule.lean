import Short.State

/-! Discard a finite prefix so that every chosen block recurs, is already
peeled, and all blocks outside this recurrent set are stationary. -/
noncomputable section
open scoped Classical
open Filter
namespace Short

variable {B : Type} [Fintype B] [Nonempty B] {d : ℕ}
    (W : B → Stream d) (k : B → ℕ)

def steps (n : ℕ) := (fun l => advance W l)^[n] k
theorem steps_succ (n : ℕ) : steps W k (n+1) = advance W (steps W k n) :=
  Function.iterate_succ_apply' _ _ _

def frequent (b : B) := ∀ n : ℕ, ∃ m ≥ n, largest W (steps W k m) = b

theorem depth_inc (i : B) : Monotone (fun n => steps W k n i) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [steps_succ]
  unfold advance inc
  split <;> omega

theorem tail_exists :
    ∃ N, ∀ n ≥ N, frequent W k (largest W (steps W k n)) ∧
      (∀ b, frequent W k b → steps W k n b ≠ 0) := by
  have h : ∀ b, ∀ᶠ n : ℕ in atTop,
      (largest W (steps W k n) = b → frequent W k b) ∧
        (frequent W k b → steps W k n b ≠ 0) := by
    intro b
    by_cases hb : frequent W k b
    · obtain ⟨m,_,hm⟩ := hb 0
      have hp : 0 < steps W k (m+1) b := by
        rw [steps_succ, advance, hm, inc_self]; omega
      filter_upwards [eventually_ge_atTop (m+1)] with n hn
      exact ⟨fun _ => hb, fun _ => Nat.ne_of_gt (hp.trans_le (depth_inc W k b hn))⟩
    · have hh := hb
      unfold frequent at hh
      push Not at hh
      obtain ⟨m,hm⟩ := hh
      filter_upwards [eventually_ge_atTop m] with n hn
      exact ⟨fun e => (hm n hn e).elim, fun h => (hb h).elim⟩
  apply eventually_atTop.1
  filter_upwards [eventually_all.mpr h] with n hn
  exact ⟨(hn _).1 rfl, fun b => (hn b).2⟩

structure Tail (W : B → Stream d) where
  atDepth : ℕ → B → ℕ
  evolve : ∀ n, atDepth (n+1) = advance W (atDepth n)
  hot : B → Prop
  chosen : ∀ n, hot (largest W (atDepth n))
  peeled : ∀ n b, hot b → atDepth n b ≠ 0
  recur : ∀ b, hot b → ∀ n, ∃ m ≥ n, largest W (atDepth m) = b

theorem makeTail : ∃ (N : ℕ) (T : Tail W), T.atDepth 0 = steps W k N := by
  obtain ⟨N,hN⟩ := tail_exists W k
  let T : Tail W :=
    { atDepth := fun n => steps W k (N+n)
      evolve := fun n => steps_succ W k (N+n)
      hot := frequent W k
      chosen := fun n => (hN (N+n) (by omega)).1
      peeled := fun n => (hN (N+n) (by omega)).2
      recur := by
        intro b hb n
        obtain ⟨m,hm,he⟩ := hb (N+n)
        refine ⟨m-N, by omega, ?_⟩
        rw [show N+(m-N) = m by omega]
        exact he }
  exact ⟨N, T, rfl⟩

namespace Tail

variable {W} (T : Tail W)

abbrev Hot := {b // T.hot b}
abbrev Cold := {b // ¬T.hot b}
abbrev h := Fintype.card T.Hot
def ix : Fin T.h ≃ T.Hot := (Fintype.equivFin _).symm

def pick (n : ℕ) : Fin T.h :=
  T.ix.symm ⟨largest W (T.atDepth n), T.chosen n⟩
@[simp] theorem ix_pick (n : ℕ) : (T.ix (T.pick n)).val = largest W (T.atDepth n) := by
  simp [pick]
theorem positive : 0 < T.h := lt_of_le_of_lt (Nat.zero_le _) (T.pick 0).isLt
theorem every (i : Fin T.h) (n : ℕ) : ∃ m ≥ n, T.pick m = i := by
  obtain ⟨m,hm,he⟩ := T.recur _ (T.ix i).property n
  exact ⟨m,hm,T.ix.injective (Subtype.ext ((T.ix_pick m).trans he))⟩

theorem steady (b : T.Cold) (n : ℕ) : T.atDepth n b.val = T.atDepth 0 b.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : largest W (T.atDepth n) ≠ b.val := fun he => b.property (he ▸ T.chosen n)
    rw [T.evolve, advance, inc_other _ hn, ih]

theorem card_split : T.h + Fintype.card T.Cold = Fintype.card B := by
  simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl T.hot)

end Tail
end Short
