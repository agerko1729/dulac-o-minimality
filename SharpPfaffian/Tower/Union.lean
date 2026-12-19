module

public import SharpPfaffian.Tower.System
public import SharpPfaffian.Tower.Translate
public import SharpPfaffian.Extension.Reduct
import all SharpLN.SharpClosure

@[expose] public section

/-!
# One sharp filtration for predicates drawn from an infinite tower

A family of generators is admitted at its exact costs whenever
it translates uniformly to bounded stages. Auxiliary predicates
from stage j enter with format at least j. Finally restrict to the
language of the specified generators.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set

namespace Tower

variable {A L : Assignment} {n F D : ℕ} {X : Set (RealSpace n)}

/-- Common stage, format, and degree-exponent bound. The
assumption concerns only the chosen generators. -/
structure Conversion (T : System A) (L : Assignment) (q : ℕ → ℕ) : Prop where
  arity : ∀ n X F D, L n X F D → n ≤ F
  zero : TrivialAtZero L
  atom : ∀ n X F D, L n X F D → 0 < D →
    Cost (T.atom (q F)) n X (q F) ((D+2)^q F)

def pool (T : System A) (L : Assignment) : Assignment :=
  fun n X F D => 0 < D ∧ (L n X F D ∨ ∃ j ≤ F, Cost (T.atom j) n X F D)

namespace Conversion

variable {T : System A} {q : ℕ → ℕ} (h : Conversion T L q)

include h

theorem inject (hx : L n X F D) : Cost (pool T L) n X F D := by
  rcases Nat.eq_zero_or_pos D with rfl | hd
  · exact constant_cost (h.arity _ _ _ _ hx) (h.zero _ _ _ hx)
  · exact Cost.atom ⟨hd, .inl hx⟩

theorem arity_pool (hx : Cost (pool T L) n X F D) : n ≤ F := by
  refine arity_le ?_ hx
  rintro n X F D ⟨_, ha | ⟨j, _, ha⟩⟩
  · exact h.arity _ _ _ _ ha
  · exact (T.sharp j).arity _ _ _ _ ha

/-- Every single expression at the given pair translates into the
same stage. The family size does not enter the new pair. -/
theorem transfer (hm : Monotone q) (hx : Cost (pool T L) n X F D) :
    Cost (T.atom (F+q F)) n X (F+q F) ((D+2)^(q F+1)) := by
  let J := F+q F
  let M := (D+2)^q F
  have hp : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have ha : ∀ n X f d, pool T L n X f d → f ≤ F → d ≤ D →
      Cost (T.atom J) n X (f+q F) (M*d) := by
    rintro n X f d ⟨hd, hx | ⟨j, hj, hx⟩⟩ hf hd'
    · have hq := hm hf
      have ht := T.retain (show q f ≤ J by unfold J; omega) (h.atom _ _ _ _ hx hd)
      have hu : (d+2)^q f ≤ M := (Nat.pow_le_pow_left (Nat.add_le_add_right hd' 2) _).trans
        (Nat.pow_le_pow_right (by omega) hq)
      exact ht.enlarge (by omega) (hu.trans (Nat.le_mul_of_pos_right _ hd))
    · have ht := T.retain (show j ≤ J by unfold J; omega) hx
      exact ht.enlarge (by omega) (Nat.le_mul_of_pos_left _ hp)
  exact (translate hp ha hx le_rfl le_rfl).enlarge le_rfl
    (by rw [pow_succ]; exact Nat.mul_le_mul_left M (by omega))

end Conversion

def total (T : System A) (q : ℕ → ℕ) (F : ℕ) :=
  let J := F+q F
  J + (q F+3)*(T.rate J J+1)

theorem total_mono (T : System A) {q : ℕ → ℕ} (hm : Monotone q) : Monotone (total T q) := by
  intro x y h
  have hk := Nat.add_le_add h (hm h)
  exact Nat.add_le_add hk (Nat.mul_le_mul (Nat.add_le_add_right (hm h) 3)
    (Nat.succ_le_succ (T.mono hk hk)))

theorem total_primrec (T : System A) {q : ℕ → ℕ} (hp : Primrec q) : Primrec (total T q) := by
  have hk := Primrec.nat_add.comp .id hp
  exact Primrec.nat_add.comp hk (Primrec.nat_mul.comp (Primrec.nat_add.comp hp (.const 3))
    (Primrec.succ.comp (T.pr.comp hk hk)))

theorem Conversion.sharp {T : System A} {q : ℕ → ℕ} (h : Conversion T L q) (hm : Monotone q) :
    Sharp (pool T L) (pool T L) (total T q) := by
  refine ⟨total_mono T hm, fun _ _ _ _ hx => h.arity_pool hx,
    trivial_cost (fun _ _ _ hx => (Nat.lt_irrefl 0 hx.1).elim),
    fun _ _ _ _ hx => Cost.atom hx, fun _ _ _ _ hx => ⟨_, _, Cost.atom hx⟩, ?_⟩
  intro n N F D X hn hX
  let J := F+q F
  let e := T.rate J J
  obtain ⟨m, hc, P, hp⟩ := (T.sharp J).cells n N J ((D+2)^(q F+1)) X hn
    (fun i => h.transfer hm (hX i))
  have hf : e ≤ total T q F := by
    have hh := Nat.le_mul_of_pos_left (e+1) (show 0 < q F+3 by omega)
    change e ≤ J + (q F+3)*(e+1)
    omega
  have hs (N : ℕ) : (N+(D+2)^(q F+1)+2)^e ≤ (N+D+2)^total T q F :=
    (Presentation.scale N D (q F+1) e).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ J))
  have hd : ((D+2)^(q F+1)+2)^e ≤ (D+2)^total T q F := by simpa only [zero_add] using hs 0
  have hj : J ≤ total T q F := Nat.le_add_right _ _
  refine ⟨m, hc.trans (hs N), P, fun i => Cost.atom ?_⟩
  exact ⟨pow_pos (by omega) _, .inr ⟨J, hj, (hp i).enlarge hf hd⟩⟩

theorem Conversion.effective {T : System A} {q : ℕ → ℕ} (h : Conversion T L q)
    (hp : Primrec q) (hm : Monotone q) : Effective L := by
  have hs : Effective (pool T L) := ⟨_, _, total_primrec T hp, h.sharp hm⟩
  exact hs.reduct fun _ _ _ _ hx => h.inject hx

end Tower

end SharpLN.Extension
