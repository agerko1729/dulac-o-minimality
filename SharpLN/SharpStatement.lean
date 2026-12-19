module

public import SharpLN.OriginalLanguage

@[expose] public section

/-!
# Direct statement of the sharp filtration in the original language

The witnesses are independent of arity, format, degree and
all real parameters. This spells out the sharp operations
and the two distinct bounds in sharp cell decomposition.
-/

namespace SharpLN.Model

open LN Filtration Set

set_option autoImplicit false

noncomputable section

structure SharpFiltration (A : Assignment) (E U : ℕ → ℕ) : Prop where
  primitiveE : Primrec E
  monotoneE : Monotone E
  primitiveU : Primrec U
  monotoneU : Monotone U
  exhaustive : ∀ n X, (∃ F D, A n X F D) ↔ (univ : Set ℝ).Definable language X
  arity : ∀ n X F D, A n X F D → n ≤ F
  monotone : ∀ n X F D f d, A n X F D → F ≤ f → D ≤ d → A n X f d
  polynomial : ∀ n (p : MvPolynomial (Fin n) ℝ), A n (zeros p) n p.totalDegree
  exponential : A 2 expGraph 2 1
  ln : ∀ n k (C : Cell n) δ f,
    OriginalCost.AtMost C δ f k → A (n+1) (graph C f) (max 2 (max k (n+1))) 1
  complement : ∀ n X F D, A n X F D → A n Xᶜ F D
  projection : ∀ n X F D, A (n+1) X F D → A n (Fin.init '' X) F D
  cylinders : ∀ n X F D, A n X F D →
    A (n+1) (Fin.tail ⁻¹' X) (F+1) D ∧ A (n+1) (Fin.init ⁻¹' X) (F+1) D
  finite : ∀ n N (X : Fin N → Set (RealSpace n)) (f d : Fin N → ℕ), 0 < N →
    (∀ i, A n (X i) (f i) (d i)) →
    A n (⋃ i, X i) (Finset.univ.sup f) (∑ i, d i) ∧
    A n (⋂ i, X i) (Finset.univ.sup f) (∑ i, d i)
  unary : ∀ X F D, A 1 X F D → Unary.IntervalPartition (Unary.trace X) ((D+2)^E F)
  components : ∀ n X F D, A n X F D → b₀ X ≤ (↑((D+2)^E F) : ℕ∞)
  cells : ∀ n N F D (X : Fin N → Set (RealSpace n)), 0 < N → (∀ i, A n (X i) F D) →
    ∃ m ≤ (N+D+2)^E F, ∃ P : Decomposition X m, ∀ i, A n (P.part i) (U F) ((D+2)^E F)
  tests : ∀ n X F D, Formula.OriginalTests n X F D → A n X F D
  formulas : ∀ n K v (p : Formula.Expr n), p.Admitted Formula.OriginalTests K → p.context ≤ v →
    A n p.meaning (K+v+1) p.degree

theorem sharp_statement (h : Formula.EffectiveOriginalFormulas) :
    ∃ A E U, SharpFiltration A E U := by
  obtain ⟨A,E,U,ha,ho,pe,me,pu,mu,hb,hc,ht,hf⟩ := h
  refine ⟨A,E,U,pe,me,pu,mu,fun _ => ha.first_order,ha.arity,
    fun _ _ _ _ _ _ => ha.mono,fun _ => ha.polynomial,ha.exponential,ho,
    fun _ _ _ _ => ha.complement,fun _ _ _ _ => ha.projection,
    fun _ _ _ _ => ha.cylinders,?_,fun _ _ _ hx => Unary.partition_of_components (hb _ _ _ _ hx),
    hb,hc,ht,hf⟩
  intro n N X f d hN hx
  have hs : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0,hN⟩,Finset.mem_univ _⟩
  simpa using ha.finite_max_sum Finset.univ hs X f d (fun i _ => hx i)

end

end SharpLN.Model
