module

public import SharpPfaffian.Tower.Union

@[expose] public section

/-!
# Prescribing degree-one charges for a chosen family

All hypotheses about the cost comparison refer to one common
tower. A qualitative definability witness in the target language
prevents the extra charges from enlarging the structure.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set

namespace Tower

variable {A L : Assignment} {q : ℕ → ℕ}

abbrev Family := (n : ℕ) → Set (RealSpace n) → ℕ → Prop

def originalFormat (n k : ℕ) := max 2 (max k n)

/-- A common primitive-recursive upper bound in the integer
presentation format on the stage, format and degree. -/
def Bounded (T : System A) (C : Family) : Prop :=
  ∃ v : ℕ → ℕ, Primrec v ∧ ∀ n X k, C n X k →
    ∃ j ≤ v k, Cost (T.atom j) n X (v k) (v k)

def Extra (L : Assignment) (C : Family) : Assignment :=
  fun n X F D => L n X F D ∨ ∃ k, C n X k ∧ F = originalFormat n k ∧ D = 1

private def running (v : ℕ → ℕ) (i : ℕ) : ℕ := Nat.rec (v 0) (fun j t => v (j+1)+t) i

private theorem running_ge (v : ℕ → ℕ) (i : ℕ) : v i ≤ running v i := by
  cases i with
  | zero => rfl
  | succ i => exact Nat.le_add_right _ _

private theorem running_mono (v : ℕ → ℕ) : Monotone (running v) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_left _ _

private theorem running_pr {v : ℕ → ℕ} (h : Primrec v) : Primrec (running v) := by
  have hk : Primrec (fun t : ℕ × ℕ => v (t.1+1)+t.2) :=
    Primrec.nat_add.comp (h.comp (Primrec.succ.comp .fst)) .snd
  have hh : Primrec₂ (fun (_ i : ℕ) => running v i) :=
    Primrec.nat_rec (.const (v 0)) (hk.comp₂ .right)
  exact hh.comp (.const 0) .id

theorem Conversion.extra {T : System A} (h : Conversion T L q)
    (hp : Primrec q) (hm : Monotone q) {C : Family} (hb : Bounded T C) :
    Effective (Extra L C) := by
  obtain ⟨v, hv, hc⟩ := hb
  let K := fun k => q k + running v k
  have hpr : Primrec K := Primrec.nat_add.comp hp (running_pr hv)
  have hmo : Monotone K := fun _ _ he => Nat.add_le_add (hm he) (running_mono v he)
  have hco : Conversion T (Extra L C) K := by
    constructor
    · rintro n X F D (hX | ⟨k, _, rfl, _⟩)
      · exact h.arity _ _ _ _ hX
      · unfold originalFormat; omega
    · rintro n X F (hX | ⟨k, _, _, he⟩)
      · exact h.zero _ _ _ hX
      · omega
    · rintro n X F D (hX | ⟨k, hX, he, rfl⟩) hd
      · have hf : q F ≤ K F := Nat.le_add_right _ _
        exact (T.retain hf (h.atom _ _ _ _ hX hd)).enlarge hf (Nat.pow_le_pow_right (by omega) hf)
      · obtain ⟨j, hj, ht⟩ := hc n X k hX
        have hl : k ≤ F := by unfold originalFormat at he; omega
        have hf : v k ≤ K F := (running_ge v k).trans ((running_mono v hl).trans (Nat.le_add_left _ _))
        have hh := Arity.index_le_power (show 2 ≤ 1+2 by decide) (K F)
        exact (T.retain (hj.trans hf) ht).enlarge hf (by omega)
  exact hco.effective hpr hmo

theorem Conversion.prescribed {T : System A} (h : Conversion T L q)
    (hp : Primrec q) (hm : Monotone q) {C : Family} (hb : Bounded T C)
    (hc : ∀ n X k, C n X k → Expressible L X) :
    ∃ B E, Primrec E ∧ Sharp L B E ∧
      ∀ n X k, C n X k → Cost B n X (originalFormat n k) 1 := by
  obtain ⟨B, E, pe, he⟩ := h.extra hp hm hb
  have hr : Conservative (Extra L C) L := by
    rintro n X F D (hx | ⟨k, hx, _⟩)
    · exact ⟨_, _, Cost.atom hx⟩
    · exact hc _ _ _ hx
  have ht : Conservative B L := by
    intro n X F D hx
    obtain ⟨_, _, hh⟩ := he.conservative _ _ _ _ hx
    exact hr.cost hh
  refine ⟨B, E, pe, ⟨he.mono, he.arity, he.zero,
    fun _ _ _ _ hx => he.generators _ _ _ _ (.inl hx), ht, he.cells⟩, ?_⟩
  exact fun n X k hx => he.generators _ _ _ _ (.inr ⟨k, hx, rfl, rfl⟩)

end Tower

end SharpLN.Extension
