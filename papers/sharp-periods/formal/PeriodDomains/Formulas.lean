module

public import PeriodDomains.Tower

@[expose] public section

/-!
# Real sign formulas with shared auxiliary variables

The first n coordinates are free. A quantifier introduces the next
real coordinate. Distinct polynomials are charged after embedding
all the tests into the common list of N coordinates. Different
formulas may have different prefix lengths and arbitrary alternations.
The proof also works for quantifiers nested inside Boolean operations.
-/

set_option autoImplicit false

noncomputable section

open Set MvPolynomial SharpLN SharpLN.LN SharpLN.Filtration
open SharpLN.SmoothSA (Pol)
open SharpLN.Delineation (ListBound region)
open SharpLN.Formula (Comparison signLiteral existsLast)

namespace SharpPeriods.Boxes

variable {k n N D : ℕ}

/-- A sign formula using at most N coordinates at once. -/
inductive SignFormula (N : ℕ) : ℕ → Type where
  | truth {n : ℕ} : SignFormula N n
  | atom {n : ℕ} (h : n ≤ N) (op : Comparison) (p : Pol n) : SignFormula N n
  | neg {n : ℕ} : SignFormula N n → SignFormula N n
  | conj {n : ℕ} : SignFormula N n → SignFormula N n → SignFormula N n
  | disj {n : ℕ} : SignFormula N n → SignFormula N n → SignFormula N n
  | ex {n : ℕ} (h : n < N) : SignFormula N (n+1) → SignFormula N n
  | all {n : ℕ} (h : n < N) : SignFormula N (n+1) → SignFormula N n

namespace SignFormula

def realize : {n : ℕ} → SignFormula N n → Set (RealSpace n)
  | _, .truth => univ
  | _, .atom _ op p => signLiteral op p
  | _, .neg s => s.realizeᶜ
  | _, .conj s t => s.realize ∩ t.realize
  | _, .disj s t => s.realize ∪ t.realize
  | _, .ex _ s => existsLast s.realize
  | _, .all _ s => {x | ∀ u, Fin.snoc x u ∈ s.realize}

def tests : {n : ℕ} → SignFormula N n → Finset (Pol N)
  | _, .truth => ∅
  | _, .atom h _ p => {rename (Fin.castLE h) p}
  | _, .neg s => s.tests
  | _, .conj s t => s.tests ∪ t.tests
  | _, .disj s t => s.tests ∪ t.tests
  | _, .ex _ s => s.tests
  | _, .all _ s => s.tests

end SignFormula

namespace SignTower

private theorem front_surj (h : k ≤ N) : Function.Surjective (Formula.front h) := by
  intro x
  refine ⟨fun i => if h : i.val < k then x ⟨i.val, h⟩ else 0, ?_⟩
  ext i
  simp [Formula.front]

/-- A test that omits the last coordinates has constant sign on
each of the lower regions, even if it was only supplied at the top. -/
theorem prefix_sign (T : SignTower N) (h : k ≤ N) (p : Pol k)
    (hp : rename (Fin.castLE h) p ∈ T.tests N)
    {x y : RealSpace k} (hy : y ∈ region (T.tests k) x) :
    (0 < eval x p ↔ 0 < eval y p) ∧ (eval x p = 0 ↔ eval y p = 0) := by
  obtain ⟨X, rfl⟩ := front_surj h x
  rw [← T.image h le_rfl X] at hy
  obtain ⟨Y, hY, rfl⟩ := hy
  have hh := hY _ hp
  rw [eval_rename, eval_rename] at hh
  exact hh

theorem lift (T : SignTower N) (h : k < N) {x y : RealSpace k}
    (hy : y ∈ region (T.tests k) x) (v : ℝ) :
    ∃ w, Fin.snoc y w ∈ region (T.tests (k+1)) (Fin.snoc x v) := by
  have he := T.init_image k h (Fin.snoc x v)
  rw [Fin.init_snoc] at he
  rw [← he] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨z (Fin.last k), by rwa [Fin.snoc_init_self]⟩

/-- Propagate truth down the stacks of a single decomposition. -/
theorem invariant (T : SignTower N) (f : SignFormula N k) (h : f.tests ⊆ T.tests N) :
    Invariant (T.tests k) f.realize := by
  induction f with
  | truth => exact fun _ _ _ => Iff.rfl
  | atom hn op p =>
    intro x y hy
    have hh := T.prefix_sign hn p (h (Finset.mem_singleton_self _)) hy
    cases op <;> simp only [SignFormula.realize, signLiteral, zeros, mem_compl_iff, mem_ofPred_eq]
    all_goals grind
  | neg _ ih => exact fun _ _ hy => (ih h _ _ hy).not
  | conj _ _ ih ih' =>
    exact fun _ _ hy => and_congr (ih (Finset.subset_union_left.trans h) _ _ hy)
      (ih' (Finset.subset_union_right.trans h) _ _ hy)
  | disj _ _ ih ih' =>
    exact fun _ _ hy => or_congr (ih (Finset.subset_union_left.trans h) _ _ hy)
      (ih' (Finset.subset_union_right.trans h) _ _ hy)
  | @ex k hk f ih =>
    have step (x y : RealSpace k) (hy : y ∈ region (T.tests k) x)
        (hx : x ∈ existsLast f.realize) : y ∈ existsLast f.realize := by
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := T.lift hk hy u
      exact ⟨v, (ih h _ _ hv).mp hu⟩
    exact fun x y hy => ⟨step x y hy, step y x (Delineation.reg_symm hy)⟩
  | @all k hk f ih =>
    have step (x y : RealSpace k) (hy : y ∈ region (T.tests k) x)
        (hx : ∀ u, Fin.snoc x u ∈ f.realize) (v : ℝ) : Fin.snoc y v ∈ f.realize := by
      obtain ⟨u, hu⟩ := T.lift hk (Delineation.reg_symm hy) v
      exact (ih h _ _ hu).mpr (hx u)
    exact fun x y hy => ⟨step x y hy, step y x (Delineation.reg_symm hy)⟩

end SignTower

/-- The decomposition is chosen before the formulas. Its cost
counts every level, including repeated tests in different regions. -/
theorem common_elimination (s : Finset (Pol N)) (hs : ListBound s D) :
    ∃ T : SignTower N, s ⊆ T.tests N ∧ 2 * T.total ≤ (D + 2)^cadExponent N ∧
      ∀ k ≤ N, ListBound (T.tests k) (Delineation.price N D) ∧
        ∀ f : SignFormula N k, f.tests ⊆ s → Invariant (T.tests k) f.realize := by
  obtain ⟨T, ht, hb⟩ := SignTower.build s hs
  exact ⟨T, ht, T.total_le hb, fun k hk => ⟨hb k hk, fun f hf => T.invariant f (hf.trans ht)⟩⟩

/-- The temporary quantified dimensions affect only the exponent.
The component may be chosen independently of the formulation. -/
theorem quantified_cost (f : SignFormula N k) (hk : k ≤ N) (hs : ListBound f.tests D) :
    Psi k f.realize (k+1) ((D + 2)^cadExponent N) ∧
      ∀ x, Psi k (connectedComponentIn f.realize x) (k+1) ((D + 2)^cadExponent N) := by
  obtain ⟨T, ht, hb⟩ := SignTower.build f.tests hs
  have hi := T.invariant f ht
  exact ⟨hi.cost hk (hb k hk), fun x => (hi.component (T.cylindrical k hk) x).cost hk (hb k hk)⟩

end SharpPeriods.Boxes
