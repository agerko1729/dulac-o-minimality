module

public import SharpLN.Formula

@[expose] public section

/-!
# The language of the LN exponential filtration

A formula is named if every non-polynomial atom is an LN graph with
an original budget or the unrestricted exponential graph. The theorem
`definable_iff_formula` identifies the operation-generated sets exactly
with the sets defined by such formulas.
-/

namespace SharpLN.Formula

open LN Filtration Set

set_option autoImplicit false

noncomputable section

namespace Expr

variable {n : ℕ}

/-- Graph atoms, polynomial literals, Boolean operations and real binders. -/
def Named : {n : ℕ} → Expr n → Prop
  | _, @pred _ a X _ d => d = 0 ∧ ∃ F, Atoms 0 a X F 1
  | _, .zero .. | _, .pos .. => True
  | _, .neg p => Named p
  | _, .both p q | _, .either p q => Named p ∧ Named q
  | _, .ex p | _, .all p => Named p

theorem admitted_mono {A : Assignment} {K K' : ℕ} (hK : K ≤ K') (p : Expr n)
    (hp : Admitted A K p) : Admitted A K' p := by
  induction p with
  | pred _ _ _ => exact ⟨hp.1.trans hK, hp.2.enlarge hK le_rfl⟩
  | zero _ | pos _ => trivial
  | neg _ ih | ex _ ih | all _ ih => exact ih hp
  | both _ _ ih₁ ih₂ | either _ _ ih₁ ih₂ => exact ⟨ih₁ hp.1, ih₂ hp.2⟩

/-- A single integer controls every graph in any fixed formula. -/
theorem named_admitted (p : Expr n) (h : p.Named) : ∃ K, Admitted (Atoms 0) K p := by
  induction p with
  | pred X σ d =>
    obtain ⟨rfl, F, hF⟩ := h
    exact ⟨F, lnExp_arity (Cost.atom hF), Cost.atom hF⟩
  | zero _ | pos _ => exact ⟨0, trivial⟩
  | neg _ ih | ex _ ih | all _ ih => exact ih h
  | both p q ih₁ ih₂ | either p q ih₁ ih₂ =>
    obtain ⟨k, hp⟩ := ih₁ h.1
    obtain ⟨l, hq⟩ := ih₂ h.2
    exact ⟨max k l, admitted_mono (le_max_left _ _) p hp, admitted_mono (le_max_right _ _) q hq⟩

private def extend {m : ℕ} (σ : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.snoc (fun i => (σ i).castSucc) (Fin.last m)

private theorem extend_comp {m : ℕ} (σ : Fin n → Fin m) (x : RealSpace m) (t : ℝ) :
    Fin.snoc x t ∘ extend σ = Fin.snoc (x ∘ σ) t := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [extend]
  · intro j
    simp [extend]

/-- Changing free coordinate positions never captures a bound variable. -/
theorem reindex (p : Expr n) (h : p.Named) {m : ℕ} (σ : Fin n → Fin m) :
    ∃ p' : Expr m, p'.Named ∧ ∀ x, x ∈ p'.meaning ↔ x ∘ σ ∈ p.meaning := by
  induction p generalizing m with
  | pred X τ d =>
    let τ' := fun i => Sum.map σ id (τ i)
    refine ⟨.pred X τ' d, h, ?_⟩
    intro x
    have he : args τ' x = args τ (x ∘ σ) := by
      funext i
      unfold args τ'
      cases τ i <;> rfl
    change args τ' x ∈ X ↔ args τ (x ∘ σ) ∈ X
    rw [he]
  | zero p =>
    refine ⟨.zero (MvPolynomial.rename σ p), trivial, ?_⟩
    intro x
    simp only [meaning, zeros, mem_ofPred_eq, MvPolynomial.eval_rename]
  | pos p =>
    refine ⟨.pos (MvPolynomial.rename σ p), trivial, ?_⟩
    intro x
    simp only [meaning, mem_ofPred_eq, MvPolynomial.eval_rename]
  | neg p ih =>
    obtain ⟨p', hp, he⟩ := ih h σ
    exact ⟨.neg p', hp, fun x => not_congr (he x)⟩
  | both p q ih₁ ih₂ =>
    obtain ⟨p', hp, hpe⟩ := ih₁ h.1 σ
    obtain ⟨q', hq, hqe⟩ := ih₂ h.2 σ
    exact ⟨.both p' q', ⟨hp, hq⟩, fun x => and_congr (hpe x) (hqe x)⟩
  | either p q ih₁ ih₂ =>
    obtain ⟨p', hp, hpe⟩ := ih₁ h.1 σ
    obtain ⟨q', hq, hqe⟩ := ih₂ h.2 σ
    exact ⟨.either p' q', ⟨hp, hq⟩, fun x => or_congr (hpe x) (hqe x)⟩
  | ex p ih =>
    obtain ⟨p', hp, he⟩ := ih h (extend σ)
    refine ⟨.ex p', hp, ?_⟩
    intro x
    simp only [meaning, existsLast, mem_ofPred_eq, he, extend_comp]
  | all p ih =>
    obtain ⟨p', hp, he⟩ := ih h (extend σ)
    refine ⟨.all p', hp, ?_⟩
    intro x
    simp only [meaning, forallLast, mem_ofPred_eq, he, extend_comp]

end Expr

/-- Exhaustiveness in both directions for the explicit graph language. -/
theorem definable_iff_formula {n : ℕ} (X : Set (RealSpace n)) :
    Definable X ↔ ∃ p : Expr n, p.Named ∧ p.meaning = X := by
  constructor
  · rintro ⟨F, D, h⟩
    induction h with
    | @atom n F D X ha =>
      have hd : D = 1 := by cases ha <;> rfl
      subst D
      refine ⟨.pred X Sum.inl 0, ⟨rfl, F, ha⟩, ?_⟩
      rfl
    | poly p => exact ⟨.zero p, trivial, rfl⟩
    | enlarge _ _ _ ih => exact ih
    | compl _ ih =>
      obtain ⟨p, hp, rfl⟩ := ih
      exact ⟨.neg p, hp, rfl⟩
    | project _ ih =>
      obtain ⟨p, hp, rfl⟩ := ih
      exact ⟨.ex p, hp, existsLast_eq _⟩
    | first _ ih =>
      obtain ⟨p, hp, rfl⟩ := ih
      obtain ⟨p', hp', he⟩ := p.reindex hp Fin.succ
      exact ⟨p', hp', Set.ext he⟩
    | last _ ih =>
      obtain ⟨p, hp, rfl⟩ := ih
      obtain ⟨p', hp', he⟩ := p.reindex hp Fin.castSucc
      exact ⟨p', hp', Set.ext he⟩
    | union _ _ ih₁ ih₂ =>
      obtain ⟨p, hp, rfl⟩ := ih₁
      obtain ⟨q, hq, rfl⟩ := ih₂
      exact ⟨.either p q, ⟨hp, hq⟩, rfl⟩
    | inter _ _ ih₁ ih₂ =>
      obtain ⟨p, hp, rfl⟩ := ih₁
      obtain ⟨q, hq, rfl⟩ := ih₂
      exact ⟨.both p q, ⟨hp, hq⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨K, hK⟩ := p.named_admitted hp
    exact ⟨K+p.context+1, p.degree, p.cost hK le_rfl⟩

end

end SharpLN.Formula
