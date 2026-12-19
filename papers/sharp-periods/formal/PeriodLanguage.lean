module

public import SharpLN.FirstOrder

/-!
# First-order comparison for the generated filtrations

This adapts `SharpLN.FirstOrder` from revision fda4407, copyright
2026 Alex Gerko (0BSD), to any assignment of graph symbols and costs.
We use it for both polydisc tuples and the smaller language naming
the Legendre oval graphs.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpPeriods.Language

open SharpLN SharpLN.LN SharpLN.Filtration Set MvPolynomial
open SharpLN.Model (values ringValue)

noncomputable section

/-- Strict order and the sets to which the assignment gives a cost. -/
inductive Relation (A : Assignment) : ℕ → Type
  | lt : Relation A 2
  | graph {n : ℕ} (S : Set (RealSpace n)) (hS : ∃ F D, A n S F D) : Relation A n

def language (A : Assignment) : FirstOrder.Language where
  Functions := FirstOrder.ringFunc
  Relations := Relation A

variable {A : Assignment}

def relationValue : {n : ℕ} → Relation A n → RealSpace n → Prop
  | _, .lt, x => x 0 < x 1
  | _, .graph S _, x => x ∈ S

instance (A : Assignment) : (language A).Structure ℝ where
  funMap := ringValue
  RelMap := relationValue

private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

variable {n a : ℕ}

abbrev InFiltration (A : Assignment) (S : Set (RealSpace n)) : Prop :=
  ∃ F D, Cost A n S F D

private theorem polynomial_term (p : Poly n) :
    ∃ t : (language A).Term ((univ : Set ℝ) ⊕ Fin n),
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
    (h : Cost A n S F D) : (univ : Set ℝ).Definable (language A) S := by
  induction h with
  | @atom n F D S hS =>
    let R : (language A).Relations n := Relation.graph S ⟨F, D, hS⟩
    refine Set.definable_iff_exists_formula_sum.mpr
      ⟨R.formula (fun i => .var (.inr i)), ?_⟩
    ext x
    rw [mem_ofPred_eq, FirstOrder.Language.Formula.realize_rel]
    rfl
  | @poly n p =>
    obtain ⟨t, ht⟩ := polynomial_term (A := A) p
    let z : (language A).Term ((univ : Set ℝ) ⊕ Fin n) := .var (.inl ⟨0, mem_univ 0⟩)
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

/-- Copy all arguments of a graph predicate, including compound ring terms,
then project away the copies. -/
private theorem polynomial_pullback {S : Set (RealSpace a)} (hS : InFiltration A S)
    (p : Fin a → Poly n) : InFiltration A (values p ⁻¹' S) := by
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

private def termPoly {α : Type*} (v : α → Poly n) : (language A).Term α → Poly n
  | .var i => v i
  | .func f ts => ringValue f fun i => termPoly v (ts i)

private theorem term_eval {α : Type*} (t : (language A).Term α) (v : α → Poly n)
    (x : RealSpace n) : eval x (termPoly v t) = t.realize (values v x) := by
  induction t with
  | var => rfl
  | func f ts ih =>
    change eval x (ringValue f fun i => termPoly v (ts i)) =
      ringValue f fun i => (ts i).realize (values v x)
    cases f <;> simp [ringValue, ih]

private theorem relation_definable (r : Relation A a) (p : Fin a → Poly n) :
    InFiltration A {x | relationValue r (values p x)} := by
  cases r with
  | graph S hS =>
    obtain ⟨F, D, h⟩ := hS
    exact polynomial_pullback ⟨F, D, Cost.atom h⟩ p
  | lt =>
    have h := Formula.positive_cost (A := A) (p 1 - p 0)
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
private theorem bounded_definable {α : Type*} (φ : (language A).BoundedFormula α a)
    (v : α → Poly n) (w : Fin a → Poly n) :
    InFiltration A {x | φ.Realize (values v x) (values w x)} := by
  induction φ generalizing n with
  | falsum =>
    have he : {x : RealSpace n | False} = zeros (1 : Poly n) := by ext; simp [zeros]
    change InFiltration A {x : RealSpace n | False}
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
    (univ : Set ℝ).Definable (language A) S ↔ InFiltration A S := by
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

end

end SharpPeriods.Language
