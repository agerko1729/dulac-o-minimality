module

public import PeriodTests
public import PeriodBoundaries
public import PeriodFamilies
public import PeriodPartitions
public import SharpLN.MainTheorem

@[expose] public section

/-!
# Effective sharp bounds for the polydisc expressions

Use the LN-exponential theorem with the regrading of SharpLN.RescaledCosts.
In the resulting filtration every polydisc expression from §2.1 keeps its
stated cost. Applying the reduct construction gives compatible sharp cells
in each of the smaller first-order languages.
-/

set_option autoImplicit false

noncomputable section

open SharpLN SharpLN.LN SharpLN.Filtration Set

namespace SharpPeriods.Boxes

theorem price_primrec : Primrec price := by
  have hp : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (hp.comp (.const 4) Primrec.succ) (Primrec.nat_mul.comp (.const 4) .id))
    (Primrec.nat_mul.comp (.const 6) (hp.comp .id (.const 3)))

private theorem degree_loss (D f e : ℕ) : (f * D + 2) ^ e ≤ (D + 2) ^ ((f + 1) * e) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have h := Presentation.Arity.index_le_power (show 2 ≤ D + 2 by omega) f
  calc
    f * D + 2 ≤ (f + 1) * (D + 2) := by nlinarith
    _ ≤ (D + 2) ^ f * (D + 2) := Nat.mul_le_mul_right _ h
    _ = _ := (pow_succ _ _).symm

private theorem regraded_with_rules :
    ∃ A E U, Rules A 0 ∧ Model.SharpFiltration A E U ∧ Primrec (boundPolyCode ∘ E) ∧
      ∀ n X F D, Psi n X F (degreeScale F D) → A n X F D := by
  obtain ⟨A, E, U, ha, ho, pe, me, pu, mu, hb, hc, ht, hf⟩ :=
    Formula.effective_original_formulas SharpLN.effective_ln_exp
  have hpos (f : ℕ) : 1 ≤ price f := (Nat.succ_le_succ (Nat.zero_le f)).trans (price_large f)
  let B := scaled A price
  let e := scaledExponent price E
  let u := scaledFormat price U
  have hB : Rules B 0 := ha.scaled price_mono hpos
  have hC := regrade_rules hB
  have keep : ∀ n X F D, A n X F D → regrade B n X F D :=
    fun _ _ _ _ h => regrade_keep hB (ha.to_scaled hpos h)
  have pf : Primrec (fun F => F + price F) := Primrec.nat_add.comp .id price_primrec
  have mf : Monotone (fun F => F + price F) := fun _ _ h => Nat.add_le_add h (price_mono h)
  have pe' : Primrec e := Primrec.nat_mul.comp (Primrec.succ.comp price_primrec) (pe.comp pf)
  have me' : Monotone e := fun _ _ h =>
    Nat.mul_le_mul (Nat.succ_le_succ (price_mono h)) (me (mf h))
  have hb' : ∀ n X F D, B n X F D → b₀ X ≤ (↑((D + 2) ^ e F) : ℕ∞) := by
    intro n X F D h
    exact (hb _ _ _ _ h.2).trans (Nat.cast_le.mpr (degree_loss D (price F) (E (F + price F))))
  have hb'' : ∀ n X F D, regrade B n X F D → b₀ X ≤ (↑((D + 2) ^ newExponent e F) : ℕ∞) := by
    intro n X F D h
    exact (hb' _ _ _ _ h).trans (Nat.cast_le.mpr (scaled_components F D (e F)))
  have pe'' := newExponent_primrec pe'
  refine ⟨regrade B, newExponent e, u, hC, ?_, boundPolyCode_primrec.comp pe'', fun _ _ _ _ h =>
    transfer ha (fun _ _ _ _ t => ht _ _ _ _ (.integer t)) h⟩
  refine ⟨pe'', newExponent_mono me', pu.comp pf, mu.comp mf, fun _ => hC.first_order, hC.arity,
    fun _ _ _ _ _ _ => hC.mono, fun _ => hC.polynomial, hC.exponential,
    fun _ _ _ _ _ h => keep _ _ _ _ (ho _ _ _ _ _ h),
    fun _ _ _ _ => hC.complement, fun _ _ _ _ => hC.projection,
    fun _ _ _ _ => hC.cylinders, ?_, fun _ _ _ h => Unary.partition_of_components (hb'' _ _ _ _ h),
    hb'', regrade_cells hB (hc.scaled ha hpos), fun _ _ _ _ h => keep _ _ _ _ (ht _ _ _ _ h),
    fun _ _ _ _ h h' => keep _ _ _ _ (hf _ _ _ _ h h')⟩
  intro n N X f d hN hx
  have hs : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  simpa using hC.finite_max_sum Finset.univ hs X f d (fun i _ => hx i)

/-- One effectively sharp filtration in the full LN-exponential language
retains every Ψ cost and admits the polynomial degree scale of §4.7. -/
theorem regraded_filtration :
    ∃ A E U, Model.SharpFiltration A E U ∧ Primrec (boundPolyCode ∘ E) ∧
      ∀ n X F D, Psi n X F (degreeScale F D) → A n X F D := by
  obtain ⟨A, E, U, _, h⟩ := regraded_with_rules
  exact ⟨A, E, U, h⟩

/-- All initial Ψ costs hold jointly. -/
theorem ambient_filtration :
    ∃ A E U, Model.SharpFiltration A E U ∧ Primrec (boundPolyCode ∘ E) ∧
      ∀ n X F D, Psi n X F D → A n X F D := by
  obtain ⟨A, E, U, ha, hc, he⟩ := regraded_filtration
  exact ⟨A, E, U, ha, hc, fun n X F D h => he n X F D (h.enlarge le_rfl (degree_keep F D))⟩

/-- Proposition 2.1 in the expression formulation, with a component
bound in every dimension. -/
theorem sharp_psi :
    ∃ E : ℕ → ℕ, Primrec E ∧ Monotone E ∧ Primrec (boundPolyCode ∘ E) ∧
      (∀ n X F D, Psi n X F D → n ≤ F ∧ b₀ X ≤ (↑((D + 2) ^ E F) : ℕ∞)) ∧
      (∀ X F D, Psi 1 X F D → Unary.IntervalPartition (Unary.trace X) ((D + 2) ^ E F)) := by
  obtain ⟨A, E, U, h, hp, he⟩ := ambient_filtration
  exact ⟨E, h.primitiveE, h.monotoneE, hp,
    fun _ _ _ _ hh => ⟨h.arity _ _ _ _ (he _ _ _ _ hh), h.components _ _ _ _ (he _ _ _ _ hh)⟩,
    fun _ _ _ hh => h.unary _ _ _ (he _ _ _ _ hh)⟩

/-- One filtration, with effective sharp cylindrical cell decomposition,
works for all the Legendre ovals, degrees and real polynomial coefficients. -/
theorem legendre_filtration :
    ∃ A E U, Model.SharpFiltration A E U ∧ Primrec (boundPolyCode ∘ E) ∧
      ∀ d : ℕ, 1 ≤ d → ∀ p q : Polynomial ℝ, p.natDegree ≤ d → q.natDegree ≤ d →
        A 2 (Legendre.graph p q) 11 (4 * d + 8) := by
  obtain ⟨A, E, U, h, hp, he⟩ := ambient_filtration
  exact ⟨A, E, U, h, hp, fun _ hd p q h₁ h₂ =>
    he _ _ _ _ (legendre_cost (Legendre.graph_cost hd p q h₁ h₂))⟩

/-- Effective sharpness in the language naming just the generators `L`.
The sharp operations are the constructors of `Cost`. -/
def Effective (L : Assignment) : Prop :=
  (∀ n (X : Set (RealSpace n)), (∃ F D, Cost L n X F D) ↔
    (univ : Set ℝ).Definable (Language.language L) X) ∧
  ∃ E : ℕ → ℕ, Primrec E ∧ Monotone E ∧ Primrec (boundPolyCode ∘ E) ∧
    (∀ n X F D, Cost L n X F D → n ≤ F ∧ b₀ X ≤ (↑((D + 2) ^ E F) : ℕ∞)) ∧
    (∀ X F D, Cost L 1 X F D → Unary.IntervalPartition (Unary.trace X) ((D + 2) ^ E F))

/-- Every expansion generated by sets of certified Ψ cost inherits effective
sharpness. This statement makes no assertion on the language of ambient cells. -/
theorem effective_of_psi {L : Assignment} (h : ∀ n X F D, L n X F D → Psi n X F D) :
    Effective L := by
  have he : ∀ n X F D, Cost L n X F D → Psi n X F D := by
    intro n X F D hx
    have hh : ∀ n X F D, L n X F D → Psi n X (F + 0) (1 * D) := by
      simpa only [add_zero, one_mul] using h
    simpa only [add_zero, one_mul] using change_generators (fun _ => 0) (fun _ => 1)
      monotone_const monotone_const (fun _ => le_rfl) hh hx
  obtain ⟨E, hp, hm, hc, hb, hu⟩ := sharp_psi
  exact ⟨fun _ X => (Language.definable_iff X).symm,
    E, hp, hm, hc, fun _ _ _ _ hx => hb _ _ _ _ (he _ _ _ _ hx),
    fun _ _ _ hx => hu _ _ _ (he _ _ _ _ hx)⟩

/-- The degree-rescaling implication of §4.7. Supplying Ψ presentations
within the specified bound suffices for effective sharpness at the original
degrees, in the language naming just those generators. -/
theorem effective_of_presentations {L : Assignment}
    (h : ∀ n X F D, L n X F D → 1 ≤ D ∧ ∃ A ≤ F, ∃ r ≤ F,
      Psi n X A ((A + 3) * (D + A + 2) ^ cadExponent r)) :
    Effective L := by
  have ht : ∀ n X F D, L n X F D → Psi n X F (degreeScale F D) := by
    intro n X F D hL
    obtain ⟨hd, A, ha, r, hr, hX⟩ := h _ _ _ _ hL
    exact hX.enlarge ha (degree_budget hd ha hr)
  obtain ⟨A, E, U, ha, hc, he⟩ := regraded_filtration
  have keep : ∀ n X F D, Cost L n X F D → A n X F D :=
    fun _ _ _ _ hx => he _ _ _ _ (degree_transfer ht hx)
  exact ⟨fun _ X => (Language.definable_iff X).symm, E, ha.primitiveE, ha.monotoneE, hc,
    fun _ _ _ _ hx => ⟨ha.arity _ _ _ _ (keep _ _ _ _ hx), ha.components _ _ _ _ (keep _ _ _ _ hx)⟩,
    fun _ _ _ hx => ha.unary _ _ _ (keep _ _ _ _ hx)⟩

theorem Effective.o_minimal {L : Assignment} (h : Effective L) {A S : Set ℝ}
    (hS : A.Definable₁ (Language.language L) S) : ∃ N, Unary.IntervalPartition S N := by
  have hs : A.Definable (Language.language L) {x : RealSpace 1 | x 0 ∈ S} := hS
  obtain ⟨F, D, hX⟩ := (h.1 1 _).mpr (hs.mono (subset_univ _))
  obtain ⟨E, _, _, _, _, hu⟩ := h.2
  exact ⟨(D + 2) ^ E F, hu _ _ _ hX⟩

/-- Proposition 2.1, with first-order exhaustion for the polydisc language. -/
theorem proposition_2_1 : Effective Leaves :=
  effective_of_psi fun _ _ _ _ h => Cost.atom h

/-- The smaller expansion naming all polynomial Legendre ovals, without
unrestricted exponential or any other tuple predicates as generators. -/
inductive Ovals : Assignment
  | oval (d : ℕ) (hd : 1 ≤ d) (p q : Polynomial ℝ) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
      Ovals 2 (Legendre.graph p q) 11 (4 * d + 8)

theorem legendre_effective : Effective Ovals := by
  apply effective_of_psi
  intro n X F D h
  cases h with
  | oval d hd p q hp hq => exact legendre_cost (Legendre.graph_cost hd p q hp hq)

theorem legendre_o_minimal {A S : Set ℝ} (h : A.Definable₁ (Language.language Ovals) S) :
    ∃ N, Unary.IntervalPartition S N :=
  legendre_effective.o_minimal h

/-- All semialgebraic Legendre families with their unscaled sign budgets. -/
inductive OvalFamilies : Assignment
  | family {b D : ℕ} (S : Set (RealSpace (b + 2))) (hd : 1 ≤ D)
      (hs : FiberDescent.SignBudget id S D) :
      OvalFamilies (b + 1) (ovalFamily S) (b + 16) D

/-- The original budget is the degree in one effective sharp filtration,
including all parameter counts, coefficients and semialgebraic cuts. -/
theorem families_effective : Effective OvalFamilies := by
  apply effective_of_presentations
  intro n X F D h
  cases h with
  | @family b d S hd hs => exact ⟨hd, b + 16, le_rfl, b + 2, by omega, ovalFamily_cost hs⟩

/-- One ambient filtration and one primitive recursive bound work for
every generator class within the rescaled Ψ budget. For each class,
the cells and all charged sets belong to its own language. -/
theorem sharp_reducts :
    ∃ A G, ∀ L : Assignment,
      (∀ n X F D, L n X F D → Psi n X F (degreeScale F D)) →
      Reduct.Sharp L (Reduct.restrict A L) G := by
  obtain ⟨A, E, U, hr, ha, _, he⟩ := regraded_with_rules
  obtain ⟨G, hg⟩ :=
    Reduct.sharp hr ha.cells ha.primitiveE ha.monotoneE ha.primitiveU ha.monotoneU
  refine ⟨A, G, fun L hL => hg L ?_ (fun _ _ _ _ hx => he _ _ _ _ (degree_transfer hL hx))⟩
  have hz : Reduct.TrivialAtZero Leaves := fun _ _ _ h => by cases h
  intro n X F h
  apply Reduct.trivial_cost hz n X F
  have hp : 0 < degreeExponent F := by unfold degreeExponent; positivity
  simpa only [degreeScale, mul_zero, zero_pow hp.ne'] using hL _ _ _ _ h

/-- The expression bound of §4.7 implies sharp cell decomposition in
the original language, with generator and expression costs retained. -/
theorem sharp_of_presentations {L : Assignment}
    (h : ∀ n X F D, L n X F D → 1 ≤ D ∧ ∃ A ≤ F, ∃ r ≤ F,
      Psi n X A ((A + 3) * (D + A + 2) ^ cadExponent r)) :
    ∃ B G, Reduct.Sharp L B G := by
  obtain ⟨A, G, hg⟩ := sharp_reducts
  refine ⟨Reduct.restrict A L, G, hg L ?_⟩
  intro n X F D hL
  obtain ⟨hd, k, hk, r, hr, hx⟩ := h _ _ _ _ hL
  exact hx.enlarge hk (degree_budget hd hk hr)

/-- Retain all charges in three respective first-order languages,
with the same effective bounds for their sharp decompositions. -/
def CellClaims : Prop :=
  ∃ A G, Reduct.Sharp Leaves (Reduct.restrict A Leaves) G ∧
    Reduct.Sharp Ovals (Reduct.restrict A Ovals) G ∧
    Reduct.Sharp OvalFamilies (Reduct.restrict A OvalFamilies) G

theorem cells_verified : CellClaims := by
  obtain ⟨A, G, hg⟩ := sharp_reducts
  refine ⟨A, G, hg Leaves ?_, hg Ovals ?_, hg OvalFamilies ?_⟩
  · exact fun _ _ F D h => (Cost.atom h).enlarge le_rfl (degree_keep F D)
  · intro n X F D h
    cases h with
    | oval d hd p q hp hq =>
      exact (legendre_cost (Legendre.graph_cost hd p q hp hq)).enlarge le_rfl (degree_keep _ _)
  · intro n X F D h
    cases h with
    | @family b d S hd hs =>
      exact (ovalFamily_cost hs).enlarge le_rfl (degree_budget hd le_rfl (by omega))

/-- All three languages are effectively sharp. The ambient statement
shares a single assignment, with cells, across the two kinds of oval
graphs and all polydisc expressions. -/
def Claims : Prop :=
  Effective Leaves ∧ Effective Ovals ∧ Effective OvalFamilies ∧
    ∃ A E U, Model.SharpFiltration A E U ∧ Primrec (boundPolyCode ∘ E) ∧
      (∀ n X F D, Psi n X F D → A n X F D) ∧
      (∀ d : ℕ, 1 ≤ d → ∀ p q : Polynomial ℝ, p.natDegree ≤ d → q.natDegree ≤ d →
        A 2 (Legendre.graph p q) 11 (4 * d + 8)) ∧
      (∀ b D : ℕ, 1 ≤ D → ∀ S : Set (RealSpace (b + 2)), FiberDescent.SignBudget id S D →
        A (b + 1) (ovalFamily S) (b + 16) D)

theorem verified : Claims := by
  obtain ⟨A, E, U, ha, hc, he⟩ := regraded_filtration
  have keep : ∀ n X F D, Psi n X F D → A n X F D :=
    fun n X F D h => he n X F D (h.enlarge le_rfl (degree_keep F D))
  refine ⟨proposition_2_1, legendre_effective, families_effective, A, E, U, ha, hc, keep, ?_, ?_⟩
  · exact fun _ hd p q hp hq => keep _ _ _ _ (legendre_cost (Legendre.graph_cost hd p q hp hq))
  · intro b D hd S hs
    apply he
    exact (ovalFamily_cost hs).enlarge le_rfl (degree_budget hd le_rfl (by omega))

end SharpPeriods.Boxes
