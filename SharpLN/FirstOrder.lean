module

public import SharpLN.Unary
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Definability
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# First-order definability in the ordered real field with LN and exponential graphs

The language uses Mathlib's ring function symbols and names the order and
all the graph generators as relations. A graph symbol makes no choice of
values for a partial function outside its domain. Polynomial coefficients
and real arguments of graph predicates can be arbitrary parameters.

The equivalence with the sharp filtration does not require any bounds on
the number of connected components.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Model

open LN Filtration Set MvPolynomial

noncomputable section

/-- Strict order and the graphs assigned an initial cost. -/
inductive Relation : ℕ → Type
  | lt : Relation 2
  | graph {n : ℕ} (S : Set (RealSpace n)) (hS : ∃ F, Atoms 0 n S F 1) : Relation n

/-- The language of ordered rings with the LN and real exponential graphs. -/
def language : FirstOrder.Language where
  Functions := FirstOrder.ringFunc
  Relations := Relation

def ringValue {R : Type*} [CommRing R] :
    {n : ℕ} → FirstOrder.ringFunc n → (Fin n → R) → R
  | _, .add, x => x 0 + x 1
  | _, .mul, x => x 0 * x 1
  | _, .neg, x => -x 0
  | _, .zero, _ => 0
  | _, .one, _ => 1

def relationValue : {n : ℕ} → Relation n → RealSpace n → Prop
  | _, .lt, x => x 0 < x 1
  | _, .graph S _, x => x ∈ S

instance : language.Structure ℝ where
  funMap := ringValue
  RelMap := relationValue

private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

variable {n a : ℕ}

private theorem polynomial_term (p : Poly n) :
    ∃ t : language.Term ((univ : Set ℝ) ⊕ Fin n),
      ∀ x : RealSpace n, t.realize (Sum.elim (↑) x) = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨.var (.inl ⟨c, mem_univ c⟩), fun x => (eval_C c).symm⟩
  | add p q hp hq =>
    obtain ⟨t, ht⟩ := hp
    obtain ⟨s, hs⟩ := hq
    refine ⟨.func FirstOrder.ringFunc.add ![t, s], fun x => ?_⟩
    change t.realize (Sum.elim (↑) x) + s.realize (Sum.elim (↑) x) = _
    rw [ht, hs, eval_add]
  | mul_X p i hp =>
    obtain ⟨t, ht⟩ := hp
    refine ⟨.func FirstOrder.ringFunc.mul ![t, .var (.inr i)], fun x => ?_⟩
    change t.realize (Sum.elim (↑) x) * x i = _
    rw [ht, eval_mul, eval_X]

/-- The sharp operations preserve first-order definability over real parameters. -/
theorem definable_of_cost {S : Set (RealSpace n)} {F D : ℕ}
    (h : Cost (Atoms 0) n S F D) : (univ : Set ℝ).Definable language S := by
  induction h with
  | @atom n F D S hS =>
    have hD : D = 1 := by cases hS <;> rfl
    subst D
    let R : language.Relations n := Relation.graph S ⟨F, hS⟩
    refine Set.definable_iff_exists_formula_sum.mpr
      ⟨R.formula (fun i => .var (.inr i)), ?_⟩
    ext x
    rw [mem_ofPred_eq, FirstOrder.Language.Formula.realize_rel]
    rfl
  | @poly n p =>
    obtain ⟨t, ht⟩ := polynomial_term p
    let z : language.Term ((univ : Set ℝ) ⊕ Fin n) := .var (.inl ⟨0, mem_univ 0⟩)
    refine Set.definable_iff_exists_formula_sum.mpr ⟨t.equal z, ?_⟩
    ext x
    rw [mem_ofPred_eq, FirstOrder.Language.Formula.realize_equal, ht]
    rfl
  | enlarge _ _ _ ih => exact ih
  | compl _ ih => exact ih.compl
  | project _ ih => exact ih.image_comp Fin.castSucc
  | first _ ih => exact ih.preimage_comp Fin.succ
  | last _ ih => exact ih.preimage_comp Fin.castSucc
  | union _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | inter _ _ ih₁ ih₂ => exact ih₁.inter ih₂

/-- Evaluate a list of polynomials at the same tuple of coordinates. -/
def values {α : Type*} (p : α → MvPolynomial (Fin n) ℝ) (x : RealSpace n) : α → ℝ :=
  fun i => eval x (p i)

/-- Copy all arguments of a graph predicate, including compound ring terms,
then project away the copies. -/
private theorem polynomial_pullback {S : Set (RealSpace a)} (hS : Filtration.Definable S)
    (p : Fin a → Poly n) : Filtration.Definable (values p ⁻¹' S) := by
  obtain ⟨F, D, h⟩ := hS
  let T := Formula.front (Nat.le_add_right n a)
  let B := Formula.back (Nat.le_add_left a n)
  let q : Poly (n+a) := ∑ i, (X (Formula.rightIndex (Nat.le_add_left a n) i)
    - rename (Fin.castLE (Nat.le_add_right n a)) (p i)) ^ 2
  have hq (x : RealSpace (n+a)) : x ∈ zeros q ↔ B x = values p (T x) := by
    change eval x q = 0 ↔ _
    simp only [q, map_sum, eval_pow, eval_sub, eval_X, eval_rename]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, sub_eq_zero, funext_iff]
    rfl
  have he : values p ⁻¹' S = T '' (B ⁻¹' S ∩ zeros q) := by
    ext x
    constructor
    · intro hx
      let y := Fin.append x (values p x)
      have ht : T y = x := funext fun i => Fin.append_left _ _ i
      have hb : B y = values p x := by
        funext i
        have hi : Formula.rightIndex (Nat.le_add_left a n) i = Fin.natAdd n i := by
          apply Fin.ext
          simp [Formula.rightIndex]
        change Fin.append x (values p x) (Formula.rightIndex _ i) = _
        rw [hi, Fin.append_right]
      exact ⟨y, ⟨by rwa [mem_preimage, hb], by rw [hq, ht, hb]⟩, ht⟩
    · rintro ⟨y, ⟨hy, hqy⟩, rfl⟩
      change values p (T y) ∈ S
      rw [← (hq y).mp hqy]
      exact hy
  rw [he]
  have hi := (Formula.first_many (Nat.le_add_left a n) S h).inter (Cost.poly q)
  exact ⟨_, _, Formula.project_many (Nat.le_add_right n a) _ hi⟩

private def termPoly {α : Type*} (v : α → Poly n) : language.Term α → Poly n
  | .var i => v i
  | .func f ts => ringValue f fun i => termPoly v (ts i)

private theorem term_eval {α : Type*} (t : language.Term α) (v : α → Poly n)
    (x : RealSpace n) : eval x (termPoly v t) = t.realize (values v x) := by
  induction t with
  | var => rfl
  | func f ts ih =>
    change eval x (ringValue f fun i => termPoly v (ts i)) =
      ringValue f fun i => (ts i).realize (values v x)
    cases f <;> simp [ringValue, ih]

private theorem relation_definable (r : Relation a) (p : Fin a → Poly n) :
    Filtration.Definable {x | relationValue r (values p x)} := by
  cases r with
  | graph S hS =>
    obtain ⟨F, h⟩ := hS
    exact polynomial_pullback ⟨F, 1, Cost.atom h⟩ p
  | lt =>
    have h := Formula.positive_cost (A := Atoms 0) (p 1 - p 0)
    simp only [eval_sub, sub_pos] at h
    exact ⟨_, _, h⟩

private theorem values_sum {α β : Type*} (v : α → Poly n) (w : β → Poly n)
    (x : RealSpace n) :
    values (Sum.elim v w) x = Sum.elim (values v x) (values w x) := by
  funext i
  cases i <;> rfl

private def lift {α : Type*} (v : α → Poly n) : α → Poly (n+1) :=
  fun i => rename Fin.castSucc (v i)

private theorem values_lift {α : Type*} (v : α → Poly n) (x : RealSpace n) (t : ℝ) :
    values (lift v) (Fin.snoc x t) = values v x := by
  have he : Fin.snoc x t ∘ Fin.castSucc = x := by funext i; simp
  funext i
  simp only [values, lift, eval_rename, he]

private theorem values_snoc (w : Fin a → Poly n) (x : RealSpace n) (t : ℝ) :
    values (Fin.snoc (lift w) (X (Fin.last n))) (Fin.snoc x t) =
      Fin.snoc (values w x) t := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [values]
  · intro j
    simp only [values, Fin.snoc_castSucc]
    exact congrFun (values_lift w x t) j

/-- Both free and bound variables can already stand for ring terms.
Extending the bound-variable tuple uses a fresh last coordinate. -/
private theorem bounded_definable {α : Type*} (φ : language.BoundedFormula α a)
    (v : α → Poly n) (w : Fin a → Poly n) :
    Filtration.Definable {x | φ.Realize (values v x) (values w x)} := by
  induction φ generalizing n with
  | falsum =>
    have he : {x : RealSpace n | False} = zeros (1 : Poly n) := by ext; simp [zeros]
    change Filtration.Definable {x : RealSpace n | False}
    rw [he]
    exact ⟨_, _, Cost.poly _⟩
  | equal s t =>
    let p := termPoly (Sum.elim v w) s - termPoly (Sum.elim v w) t
    have he : {x | (FirstOrder.Language.BoundedFormula.equal s t).Realize
        (values v x) (values w x)} = zeros p := by
      ext x
      simp only [mem_ofPred_eq, zeros, p, eval_sub, sub_eq_zero, term_eval, values_sum,
        FirstOrder.Language.BoundedFormula.Realize]
    rw [he]
    exact ⟨_, _, Cost.poly _⟩
  | rel r ts =>
    let p := fun i => termPoly (Sum.elim v w) (ts i)
    have he (x : RealSpace n) : values p x =
        fun i => (ts i).realize (Sum.elim (values v x) (values w x)) := by
      funext i
      change eval x (termPoly (Sum.elim v w) (ts i)) = _
      rw [term_eval, values_sum]
    have h := relation_definable r p
    simp only [he] at h
    exact h
  | imp φ ψ ih₁ ih₂ =>
    obtain ⟨F, D, hφ⟩ := ih₁ v w
    obtain ⟨G, E, hψ⟩ := ih₂ v w
    have he : {x | (φ.imp ψ).Realize (values v x) (values w x)} =
        {x | φ.Realize (values v x) (values w x)}ᶜ ∪
          {x | ψ.Realize (values v x) (values w x)} := by
      ext x
      exact imp_iff_not_or
    rw [he]
    exact ⟨_, _, hφ.compl.union hψ⟩
  | all φ ih =>
    obtain ⟨F, D, hφ⟩ := ih (lift v) (Fin.snoc (lift w) (X (Fin.last n)))
    have h := Formula.forallLast_cost hφ
    simp only [Formula.forallLast, mem_ofPred_eq, values_lift, values_snoc] at h
    exact ⟨F, D, h⟩

/-- Equivalence with Mathlib first-order definability, in every finite arity. -/
theorem definable_iff (S : Set (RealSpace n)) :
    (univ : Set ℝ).Definable language S ↔ Filtration.Definable S := by
  constructor
  · intro h
    obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp h
    let v : (univ : Set ℝ) ⊕ Fin n → Poly n := Sum.elim (fun c => C (c : ℝ)) X
    have hv (x : RealSpace n) : values v x = Sum.elim (↑) x := by
      funext i
      cases i <;> simp [values, v]
    have hd := bounded_definable φ v (Fin.elim0 : Fin 0 → Poly n)
    simpa only [hv, FirstOrder.Language.Formula.boundedFormula_realize_eq_realize] using hd
  · rintro ⟨F, D, h⟩
    exact definable_of_cost h

theorem definable_iff_named (S : Set (RealSpace n)) :
    (univ : Set ℝ).Definable language S ↔
      ∃ p : Formula.Expr n, p.Named ∧ p.meaning = S :=
  (definable_iff S).trans (Formula.definable_iff_formula S)

/-- Interval form of o-minimality for the first-order structure, over
any set of real parameters, conditional on the component estimate. -/
theorem o_minimal (hb : LNExpBound) {A S : Set ℝ} (h : A.Definable₁ language S) :
    ∃ N, Unary.IntervalPartition S N := by
  have hs : A.Definable language {x : RealSpace 1 | x 0 ∈ S} := h
  exact Unary.definable_partition hb ((definable_iff _).mp (hs.mono (subset_univ A)))

end

end SharpLN.Model
