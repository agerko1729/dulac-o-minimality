module

public import SharpLN.Regrading
public import SharpLN.ArityCosts

@[expose] public section

/-!
# Regrading linear losses in the cost of generators

A format-dependent multiplier on degree and increment
on format preserve the sharp operations. The multiplier
does not depend on the number of sets being decomposed.
-/

namespace SharpLN.Filtration

open LN Set

set_option autoImplicit false

variable {A : Assignment} {u E U : ℕ → ℕ}

def scaled (A : Assignment) (u : ℕ → ℕ) : Assignment :=
  fun n X F D => n ≤ F ∧ A n X (F+u F) (u F*D)

theorem Rules.to_scaled (h : Rules A 0) (hp : ∀ f, 1 ≤ u f) {n F D : ℕ}
    {X : Set (RealSpace n)} (hx : A n X F D) : scaled A u n X F D :=
  ⟨h.arity _ _ _ _ hx,h.closed _ _ _ _
    ((Cost.atom hx).enlarge (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (hp F)))⟩

theorem Rules.scaled (h : Rules A 0) (hm : Monotone u) (hp : ∀ f, 1 ≤ u f) :
    Rules (Filtration.scaled A u) 0 where
  arity _ _ _ _ h := h.1
  closed _ _ _ _ hx :=
    ⟨arity_le (fun _ _ _ _ hy => hy.1) hx,h.closed _ _ _ _
      (change_generators u u hm hm hp (fun _ _ _ _ hy => Cost.atom hy.2) hx)⟩
  definable _ _ _ _ hx := h.definable _ _ _ _ hx.2
  generators _ _ _ _ hx := h.to_scaled hp (h.generators _ _ _ _ hx)

private theorem degree_loss (N D f e : ℕ) : (N+f*D+2)^e ≤ (N+D+2)^((f+1)*e) := by
  have ht := Presentation.Arity.index_le_power (show 2 ≤ N+D+2 by omega) f
  have hh := Nat.mul_le_mul_right (N+D+2) ht
  rw [← pow_succ] at hh
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  apply le_trans _ hh
  nlinarith [Nat.zero_le (f*N)]

def scaledExponent (u E : ℕ → ℕ) (F : ℕ) := (u F+1)*E (F+u F)
def scaledFormat (u U : ℕ → ℕ) (F : ℕ) := U (F+u F)

theorem CellBounds.scaled (h : CellBounds A E U) (ha : Rules A 0) (hp : ∀ f, 1 ≤ u f) :
    CellBounds (Filtration.scaled A u) (scaledExponent u E) (scaledFormat u U) := by
  intro n N F D X hn hx
  obtain ⟨m,hm,Q,hQ⟩ := h n N _ _ X hn (fun i => (hx i).2)
  have hd : (u F*D+2)^E (F+u F) ≤ (D+2)^scaledExponent u E F := by
    simpa only [zero_add,scaledExponent] using degree_loss 0 D (u F) (E (F+u F))
  exact ⟨m,hm.trans (degree_loss N D _ _),Q,fun i => ha.to_scaled hp
    (ha.closed _ _ _ _ ((Cost.atom (hQ i)).enlarge le_rfl hd))⟩

/-- User-specified additional predicates can be charged directly
when they incur only the stated loss in the original graph language. -/
theorem EffectiveLNExp.scaled (h : EffectiveLNExp) (pu : Primrec u) (mu : Monotone u) (hp : ∀ f, 1 ≤ u f) :
    ∃ A : Assignment, ∃ E U : ℕ → ℕ,
      Rules A 0 ∧ Primrec E ∧ Monotone E ∧ Primrec U ∧ Monotone U ∧
      (∀ n X F D, A n X F D → b₀ X ≤ (↑((D+2)^E F) : ℕ∞)) ∧ CellBounds A E U ∧
      (∀ n X F D, n ≤ F → Cost (Atoms 0) n X (F+u F) (u F*D) → A n X F D) := by
  obtain ⟨A,E,U,hA,pE,mE,pU,mU,hb,hc⟩ := h
  have pf : Primrec (fun F => F+u F) := Primrec.nat_add.comp .id pu
  have mf : Monotone (fun F => F+u F) := fun _ _ h => Nat.add_le_add h (mu h)
  refine ⟨Filtration.scaled A u,scaledExponent u E,scaledFormat u U,hA.scaled mu hp,
    Primrec.nat_mul.comp (Primrec.succ.comp pu) (pE.comp pf),
    fun _ _ h => Nat.mul_le_mul (Nat.succ_le_succ (mu h)) (mE (mf h)),
    pU.comp pf,mU.comp mf,?_,hc.scaled hA hp,fun _ _ _ _ h hh => ⟨h,hA.contains hh⟩⟩
  intro n X F D hx
  have hd := degree_loss 0 D (u F) (E (F+u F))
  simp only [zero_add] at hd
  exact (hb _ _ _ _ hx.2).trans (Nat.cast_le.mpr hd)

end SharpLN.Filtration
