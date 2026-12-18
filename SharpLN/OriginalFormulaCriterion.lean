module

public import SharpLN.OriginalTestCharges
public import SharpLN.OriginalRegrading

@[expose] public section

/-!
# The sharp filtration and quantified formula costs in the original formats

One filtration suffices for Theorem 1.2 and Corollary 1.3,
including arbitrary real polynomial sign tests on chain
entries, unrestricted exponential, and both quantifiers.
-/

namespace SharpLN.Formula

open LN Filtration

set_option autoImplicit false

noncomputable section

def EffectiveOriginalFormulas :=
  ∃ A : Assignment, ∃ E U : ℕ → ℕ,
    Rules A 0 ∧ OriginalGraphs A ∧ Primrec E ∧ Monotone E ∧ Primrec U ∧ Monotone U ∧
    (∀ n X F D, A n X F D → b₀ X ≤ (↑((D+2)^E F) : ℕ∞)) ∧ CellBounds A E U ∧
    (∀ n X F D, OriginalTests n X F D → A n X F D) ∧
    (∀ n K v (p : Expr n), p.Admitted OriginalTests K → p.context ≤ v →
      A n p.meaning (K+v+1) p.degree)

theorem EffectiveOriginalFormulas.sharp (h : EffectiveOriginalFormulas) : EffectiveOriginalLNExp := by
  obtain ⟨A,E,U,ha,ho,pe,me,pu,mu,hb,hc,_⟩ := h
  exact ⟨A,E,U,ha,ho,pe,me,pu,mu,hb,hc⟩

private theorem transfer {A : Assignment} (h : Rules A 0)
    (ht : ∀ n X F D, OriginalTests n X F D → A n X F D)
    {n F D : ℕ} {X : Set (RealSpace n)} (hx : Cost OriginalTests n X F D) : A n X F D := by
  have hg : ∀ n X F D, OriginalTests n X F D → Cost A n X (F+0) (1*D) := by
    intro n X F D hp
    simpa only [add_zero,one_mul] using Cost.atom (ht _ _ _ _ hp)
  apply h.closed
  simpa using change_generators (fun _ => 0) (fun _ => 1) monotone_const
    monotone_const (fun _ => le_rfl) hg hx

theorem effective_original_formulas (h : EffectiveLNExp) : EffectiveOriginalFormulas := by
  obtain ⟨A,E,U,ha,pe,me,pu,mu,hb,hc,ht⟩ := effective_entry_tests h
  let B := shifted (individual A)
  let u := fun F => F+1+Individual.bound (F+1)
  have prim : Primrec u := Primrec.nat_add.comp Primrec.succ (Individual.bound_primrec.comp Primrec.succ)
  have mon : Monotone u := fun _ _ h =>
    Nat.add_le_add (Nat.succ_le_succ h) (Individual.bound_mono (Nat.succ_le_succ h))
  have hh := ha.individual
  have h₁ : Rules (individual A) 1 :=
    ⟨hh.arity,hh.closed,hh.definable,fun _ _ _ _ hx => hh.contains (exp_retain (Cost.atom hx))⟩
  have hB : Rules B 0 := h₁.shifted
  have hg : OriginalGraphs B := ha.individual_graphs.original hh
  have keep : ∀ n X F D, A n X F D → B n X F D := by
    intro n X F D hx
    have hn := ha.arity _ _ _ _ hx
    exact ⟨hn,by omega,ha.closed _ _ _ _ ((Cost.atom hx).enlarge (by omega) le_rfl)⟩
  have htest : ∀ n X F D, OriginalTests n X F D → B n X F D := by
    intro n X F D hX
    cases hX with
    | integer hx => exact keep _ _ _ _ (testAtoms_cost ha ht (Cost.atom hx))
    | graph hx => exact hg _ _ _ _ _ hx
    | chains T e op p => exact ht.original T (by omega) (by omega) e op p
  refine ⟨B,E ∘ u,U ∘ u,hB,hg,pe.comp prim,me.comp mon,pu.comp prim,mu.comp mon,
    fun _ _ _ _ hx => hb _ _ _ _ hx.2.2,?_,htest,fun _ _ _ p hp hv => transfer hB htest (p.cost hp hv)⟩
  intro n N F D X hN hx
  obtain ⟨m,hm,P,hp⟩ := hc n N (u F) D X hN (fun i => (hx i).2.2)
  exact ⟨m,hm,P,fun i => keep _ _ _ _ (hp i)⟩

end

end SharpLN.Formula
