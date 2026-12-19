module

public import SharpLN.TupleSigns
public import SharpLN.RealChainCosts
public import SharpLN.RescaledCosts

@[expose] public section

/-!
# Charging polynomial signs in original LN data (Corollary 1.3)

The filtration admits a polynomial test of degree d at
degree 1+d. Every occurrence in a formula adds two to
the degree when its arguments are copied. Coefficients
are arbitrary real numbers.
-/

namespace SharpLN.Formula

open LN Filtration Set

set_option autoImplicit false

noncomputable section

def testLoss (k : ℕ) := 32*(k+1)*(k+1)

theorem testLoss_primrec : Primrec testLoss :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const _) .succ) .succ

theorem testLoss_mono : Monotone testLoss :=
  fun _ _ h => Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ h)) (Nat.succ_le_succ h)

theorem testLoss_pos (k : ℕ) : 1 ≤ testLoss k := by
  change 0 < testLoss k
  unfold testLoss
  positivity

/-- Simultaneous tests of a tuple with a polynomial number
of bounded LN outputs. The ambient arity may include any
additional free coordinates. -/
def EntryBounds (A : Assignment) :=
  ∀ n a m K (C : Cell n) δ (e : Fin n ↪ Fin a) (g : Fin m → Space n → ℂ),
    a ≤ K → m ≤ 2*K*K → GraphBudget C δ (fun _ => 0) (16*(K+1)) →
      (∀ i, GraphBudget C δ (g i) (16*(K+1))) →
        ∀ op p, A a (entrySign C e g op p) K (1+p.totalDegree)

theorem effective_entry_tests (h : EffectiveLNExp) :
    ∃ A : Assignment, ∃ E U : ℕ → ℕ,
      Rules A 0 ∧ Primrec E ∧ Monotone E ∧ Primrec U ∧ Monotone U ∧
      (∀ n X F D, A n X F D → b₀ X ≤ (↑((D+2)^E F) : ℕ∞)) ∧
      CellBounds A E U ∧ EntryBounds A := by
  obtain ⟨A,E,U,ha,pe,me,pu,mu,hb,hc,ht⟩ := h.scaled testLoss_primrec testLoss_mono testLoss_pos
  refine ⟨A,E,U,ha,pe,me,pu,mu,hb,hc,?_⟩
  intro n a m K C δ e g hn hm hz hg op p
  have hh := entrySign_cost C e g hz hg (by omega) op p
  refine ht _ _ _ _ hn (hh.enlarge ?_ ?_)
  · unfold testLoss
    nlinarith
  · have h₁ : 3*m+5 ≤ testLoss K := by unfold testLoss; nlinarith
    have h₂ := Nat.le_mul_of_pos_left p.totalDegree (testLoss_pos K)
    rw [Nat.mul_add,mul_one]
    omega

theorem graph_enlarge {n k K : ℕ} {C : Cell n} {δ : ℝ} {f : Space n → ℂ}
    (h : GraphBudget C δ f k) (hk : k ≤ K) : GraphBudget C δ f K := by
  obtain ⟨hp,hl,ho,hr,hf,c,t,hc,ht,hh⟩ := h
  exact ⟨hp,hl,ho,hr,hf,c,t,hc,ht,hh.trans (Nat.cast_le.mpr hk)⟩

theorem EntryBounds.real_chains {A : Assignment} (h : EntryBounds A)
    {n a r K F : ℕ} {C : Cell n} {δ : ℝ} (T : BoundedChains C δ r K)
    (hr : T.real) (hk : K ≤ F) (ha : a ≤ F)
    (e : Fin n ↪ Fin a) (op : Comparison) (p : MvPolynomial (Fin (a+T.total)) ℝ) :
    A a (entrySign C e T.entry op p) F (1+p.totalDegree) := by
  have hm := Nat.mul_le_mul hk hk
  have hf : 3*K+2 ≤ 16*(F+1) := by omega
  exact h _ _ _ _ _ _ e _ ha (T.total_le.trans (hm.trans (by nlinarith)))
    (graph_enlarge T.domain_budget hf) (fun i => graph_enlarge (T.entry_budget hr i) hf) _ _

/-- The same filtration applies after both kinds of
quantifier, with the accumulated degree of all literals. -/
theorem formula_cost {A : Assignment} (h : Rules A 0) {n K v : ℕ} (p : Expr n)
    (ha : p.Admitted A K) (hv : p.context ≤ v) : A n p.meaning (K+v+1) p.degree :=
  h.closed _ _ _ _ (p.cost ha hv)

end

end SharpLN.Formula
