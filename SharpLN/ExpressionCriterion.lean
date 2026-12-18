module

public import SharpLN.ChainSignCriterion
public import SharpLN.ComplexChainCosts

@[expose] public section

/-!
# Quantified formulas in LN data and unrestricted exponentiation

The predicate language admits signs in the real and imaginary
entries of finitely many complex chains on the given real
domain. Extra free variables and arbitrary real coefficients
are allowed. The formula charge counts each occurrence.
-/

namespace SharpLN.Formula

open LN Filtration Presentation Set

set_option autoImplicit false

noncomputable section

variable {n r K a F : ℕ} {C : Cell n} {δ : ℝ} {A : Assignment}

/-- Real components followed by imaginary components. -/
def chainValues (T : BoundedChains C δ r K) (x : RealSpace n) :
    RealSpace (T.total+T.total) :=
  Fin.append (fun i => (T.entry i (liftReal x)).re) (fun i => (T.entry i (liftReal x)).im)

/-- A polynomial comparison on original coordinates, extra
variables, and complex LN entries. It is false off the domain. -/
def chainSign (T : BoundedChains C δ r K) (e : Fin n ↪ Fin a) (op : Comparison)
    (p : MvPolynomial (Fin (a+(T.total+T.total))) ℝ) : Set (RealSpace a) :=
  {x | project e x ∈ C.realDomain ∧ join (x,chainValues T (project e x)) ∈ signLiteral op p}

theorem EntryBounds.chains (h : EntryBounds A) (T : BoundedChains C δ r K)
    (hk : K ≤ F) (ha : a ≤ F) (e : Fin n ↪ Fin a) (op : Comparison)
    (p : MvPolynomial (Fin (a+(T.total+T.total))) ℝ) :
    A a (chainSign T e op p) F (1+p.totalDegree) := by
  let g := Fin.append (T.part false) (T.part true)
  have hg (i : Fin (T.total+T.total)) : GraphBudget C δ (g i) (16*(F+1)) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [g,Fin.append_left]
      exact graph_enlarge (T.part_budget false _) (by omega)
    simp only [g,Fin.append_right]
    exact graph_enlarge (T.part_budget true _) (by omega)
  have hv (x : RealSpace n) : chainValues T x = fun i => (g i (liftReal x)).re := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [chainValues,g,Fin.append_left,Fin.append_right,T.part_lift,Complex.ofReal_re] <;> rfl
  have hd : chainSign T e op p = entrySign C e g op p := by
    simp only [chainSign,entrySign,hv]
  have hm := T.total_le.trans (Nat.mul_le_mul hk hk)
  rw [hd]
  exact h _ _ _ _ _ _ e g ha (by nlinarith) (graph_enlarge T.domain_budget (by omega)) hg _ _

/-- The graph and sign-test charges in Corollary 1.3. -/
inductive TestAtoms : Assignment where
  | graph {n X F D} (h : Atoms 0 n X F D) : TestAtoms n X F D
  | chains {n r k a} {C : Cell n} {δ : ℝ} (T : BoundedChains C δ r k) (e : Fin n ↪ Fin a)
      (op : Comparison) (p : MvPolynomial (Fin (a+(T.total+T.total))) ℝ) :
      TestAtoms a (chainSign T e op p) (max 2 (max k a)) (1+p.totalDegree)
  | realChains {n r k a} {C : Cell n} {δ : ℝ} (T : BoundedChains C δ r k) (hr : T.real)
      (e : Fin n ↪ Fin a) (op : Comparison) (p : MvPolynomial (Fin (a+T.total)) ℝ) :
      TestAtoms a (entrySign C e T.entry op p) (max 2 (max k a)) (1+p.totalDegree)

theorem Expr.admits_test {X : Set (RealSpace a)} {d : ℕ} (ha : a ≤ K)
    (h : TestAtoms a X F (1+d)) (hk : F ≤ K) (σ : Fin a → Arg n) :
    Expr.Admitted TestAtoms K (.pred X σ d) := ⟨ha,(Cost.atom h).enlarge hk le_rfl⟩

theorem testAtoms_cost (ha : Rules A 0) (ht : EntryBounds A) {X : Set (RealSpace n)} {D : ℕ}
    (h : Cost TestAtoms n X F D) : A n X F D := by
  have hu : ∀ n X F D, TestAtoms n X F D → Cost A n X (F+0) (1*D) := by
    intro n X F D hx
    rw [add_zero,one_mul]
    apply Cost.atom
    cases hx with
    | graph h => exact ha.generators _ _ _ _ h
    | chains T e op p => exact ht.chains T (by omega) (by omega) e op p
    | realChains T hr e op p => exact ht.real_chains T hr (by omega) (by omega) e op p
  apply ha.closed
  simpa using change_generators (fun _ => 0) (fun _ => 1) monotone_const
    monotone_const (fun _ => le_rfl) hu h

/-- One exhaustive sharp filtration supplies both the
decomposition and the stated costs for every formula. -/
def EffectiveTestFormulas :=
  ∃ A : Assignment, ∃ E U : ℕ → ℕ,
    Rules A 0 ∧ Primrec E ∧ Monotone E ∧ Primrec U ∧ Monotone U ∧
    (∀ n X F D, A n X F D → b₀ X ≤ (↑((D+2)^E F) : ℕ∞)) ∧ CellBounds A E U ∧
    (∀ n X F D, TestAtoms n X F D → A n X F D) ∧
    (∀ n K v (p : Expr n), p.Admitted TestAtoms K → p.context ≤ v →
      A n p.meaning (K+v+1) p.degree)

theorem effective_test_formulas (h : EffectiveLNExp) : EffectiveTestFormulas := by
  obtain ⟨A,E,U,ha,pe,me,pu,mu,hb,hc,ht⟩ := effective_entry_tests h
  exact ⟨A,E,U,ha,pe,me,pu,mu,hb,hc,fun _ _ _ _ hx => testAtoms_cost ha ht (Cost.atom hx),
    fun _ _ _ p hp hv => testAtoms_cost ha ht (p.cost hp hv)⟩

end

end SharpLN.Formula
