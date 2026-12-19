module

public import SharpLN.OrdinaryNoetherian
public import Mathlib.Algebra.MvPolynomial.Rename

@[expose] public section

/-!
# Transferring trajectory cutoffs by polynomial substitutions

When a substitution intertwines two fields on the variables,
it intertwines differentiation on the entire polynomial ring.
This transfers cutoffs to coefficient specializations.
-/

namespace SharpLN.Ordinary

open MvPolynomial PathPolynomial

noncomputable section

set_option autoImplicit false

variable {σ τ : Type} [Fintype σ] [Fintype τ]
  (V : PolyField σ) (W : PolyField τ) (g : σ → MvPolynomial τ ℝ)

def Intertwines := ∀ i, diff W (g i) = (V i).eval₂ C g

variable {V W g}

theorem Intertwines.diff (h : Intertwines V W g) (p : MvPolynomial σ ℝ) :
    PathPolynomial.diff W (p.eval₂ C g) = (PathPolynomial.diff V p).eval₂ C g := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, diff_add, hp, hq]
  | mul_X p i hp => simp only [eval₂_mul, eval₂_X, eval₂_add, diff_mul, diff_X, hp, h i]

theorem Intertwines.test (h : Intertwines V W g) (p : MvPolynomial σ ℝ) (n : ℕ) :
    PathPolynomial.test W (p.eval₂ C g) n = (PathPolynomial.test V p n).eval₂ C g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [PathPolynomial.test, PathPolynomial.test, ih, h.diff]

def ScalarCutoff (V : PolyField σ) (p : MvPolynomial σ ℝ) (n : ℕ) : Prop :=
  ∀ x, (∀ k, k ≤ n → eval x (PathPolynomial.test V p k) = 0) → p ∈ flatIdeal V x

theorem ScalarCutoff.mono {n m : ℕ} {p : MvPolynomial σ ℝ} (h : ScalarCutoff V p n) (hn : n ≤ m) :
    ScalarCutoff V p m := fun x hx => h x (fun k hk => hx k (hk.trans hn))

theorem Intertwines.cutoff (h : Intertwines V W g) {p : MvPolynomial σ ℝ} {n : ℕ}
    (hc : ScalarCutoff V p n) : ScalarCutoff W (p.eval₂ C g) n := by
  intro x hx
  let y := fun i => eval x (g i)
  have he (k : ℕ) : eval x (PathPolynomial.test W (p.eval₂ C g) k) =
      eval y (PathPolynomial.test V p k) := by
    have h' : (eval x).comp C = RingHom.id ℝ := by ext a; simp
    rw [h.test, eval_eval₂, h', eval₂_id]
  exact fun k => (he k).trans (hc y (fun j hj => (he j).symm.trans (hx j hj)) k)

omit [Fintype σ] [Fintype τ] in
theorem specialization {υ : Type} (f : υ → σ) (p : MvPolynomial υ ℝ) (v : υ → τ)
    (h : ∀ j, g (f j) = X (v j)) : (rename f p).eval₂ C g = rename v p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hp, h i]

end
end SharpLN.Ordinary
