module

public import SemialgebraicProjection
public import Orders

/-!
# Ordered real field formulas with parameters

Eliminate the bound variables in the semantics of a first-order formula,
allowing arbitrary polynomial substitutions for its free variables. A
finite-dimensional change of coordinates then treats the Cartesian
definability predicate of the section theorems.
-/

@[expose] public section
noncomputable section

namespace Speissegger.Orders
open Set SignType FirstOrder.Language
set_option autoImplicit false

private lemma term {E α : Type} [AddCommGroup E] [Module ℝ E]
    (t : pure.Term α) (v : E → α → ℝ) (hv : ∀ i, Poly (fun x => v x i)) :
    Poly (fun x => t.realize (v x)) := by
  induction t with
  | var i => exact hv i
  | func f ts ih =>
    cases f
    · exact (ih 0).add (ih 1)
    · exact (ih 0).mul (ih 1)

private lemma bounded {E α : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (φ : pure.BoundedFormula α n) (v : E → α → ℝ) (b : E → Fin n → ℝ)
    (hv : ∀ i, Poly (fun x => v x i)) (hb : ∀ i, Poly (fun x => b x i)) :
    Semialgebraic (fun x => φ.Realize (v x) (b x)) := by
  induction φ generalizing E with
  | falsum => exact .fixed False
  | equal t u =>
    have H (i) : Poly (fun x => Sum.elim (v x) (b x) i) := by
      cases i with
      | inl i => exact hv i
      | inr i => exact hb i
    exact .eq (term t _ H) (term u _ H)
  | rel r ts =>
    have H (i) : Poly (fun x => Sum.elim (v x) (b x) i) := by
      cases i with
      | inl i => exact hv i
      | inr i => exact hb i
    cases r with
    | less => exact .lt (term (ts 0) _ H) (term (ts 1) _ H)
    | named _ h => exact h.elim
  | imp φ ψ ih jh =>
    exact ((ih v b hv hb).neg.either (jh v b hv hb)).congr fun _ => imp_iff_not_or.symm
  | all φ ih =>
    let V (w : E × ℝ) := v w.1
    let B (w : E × ℝ) : Fin _ → ℝ := Fin.snoc (b w.1) w.2
    have hV (i) : Poly (fun w => V w i) := (hv i).pull (LinearMap.fst ℝ E ℝ)
    have hB (i) : Poly (fun w => B w i) := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [B,Fin.snoc_last]
        exact .linear (LinearMap.snd ℝ E ℝ)
      · simp only [B,Fin.snoc_castSucc]
        exact (hb j).pull (LinearMap.fst ℝ E ℝ)
    apply (ih V B hV hB).neg.project.neg.congr
    intro x
    change (¬ ∃ t, ¬ φ.Realize (v x) (Fin.snoc (b x) t)) ↔
      ∀ t, φ.Realize (v x) (Fin.snoc (b x) t)
    simp

theorem semialgebraic_of_definable {ι : Type} {A : Set ℝ} {S : Set (ι → ℝ)}
    (h : A.Definable pure S) : Semialgebraic S := by
  obtain ⟨φ,rfl⟩ := definable_iff_exists_formula_sum.mp h
  unfold Formula.Realize
  refine bounded φ (fun x => Sum.elim Subtype.val x) _ ?_ ?_
  · rintro (a | i)
    · exact .const a.val
    · exact .linear (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)
  · exact fun i => Fin.elim0 i

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E}

/-- Ordered-field definability with parameters implies semialgebraicity. -/
theorem Defined.semialgebraic (h : Defined pure S) : Semialgebraic S := by
  obtain ⟨n,T,p,hT,rfl⟩ := h.given
  exact (semialgebraic_of_definable hT).pull p.toLinearMap

private lemma poly_map {f : E → ℝ} (h : Poly f) : Map pure f := by
  induction h with
  | const a => exact .const a
  | linear l => exact .linear (LinearMap.toContinuousLinearMap l)
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem Semialgebraic.defined (h : Semialgebraic S) : Defined pure S := by
  induction h with
  | test h v =>
    have hp := poly_map h
    have hz : Map pure (fun _ : E => (0 : ℝ)) := .const 0
    cases v <;> simp only [zero_eq_zero,neg_eq_neg_one,pos_eq_one,sign_eq_zero_iff,
      sign_eq_one_iff,sign_eq_neg_one_iff]
    · exact hp.eq hz
    · exact hp.lt hz
    · exact hz.lt hp
  | neg _ h => exact h.compl
  | both _ _ h k => exact h.inter k

theorem defined_iff_semialgebraic : Defined pure S ↔ Semialgebraic S :=
  ⟨Defined.semialgebraic,Semialgebraic.defined⟩

/-- Tarski–Seidenberg for finite-dimensional real projections. -/
theorem Semialgebraic.projection {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {T : Set (E × F)} (h : Semialgebraic T) :
    Semialgebraic {x | ∃ y : F, (x,y) ∈ T} :=
  (Defined.ex (P := fun w => w ∈ T) h.defined).semialgebraic

end Speissegger.Orders
