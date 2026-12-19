module

public import SharpLN.OrdinaryIdeal
import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

/-!
# Finite trajectory tests for a fixed polynomial system

The Hilbert basis theorem gives a cutoff independent of the
evaluation point. This qualitative assertion has no bound
on the cutoff in terms of the dimensions and degrees.
-/

namespace SharpLN.Ordinary

open MvPolynomial Set

noncomputable section

set_option autoImplicit false

variable {σ ι : Type} [Fintype σ] (V : PolyField σ) (p : ι → MvPolynomial σ ℝ)

def Cutoff (n : ℕ) : Prop :=
  ∀ x, (∀ i k, k ≤ n → eval x (PathPolynomial.test V (p i) k) = 0) →
    ∀ i, p i ∈ flatIdeal V x

theorem exists_cutoff : ∃ n, Cutoff V p n := by
  classical
  let P : ι × ℕ → MvPolynomial σ ℝ := fun u => PathPolynomial.test V (p u.1) u.2
  have hf : (Ideal.span (range P)).FG := IsNoetherian.noetherian _
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range P)).mp hf
  have hj : ∀ f : s, ∃ u, P u = f.val := fun f => hs f.prop
  choose j hj using hj
  let n := Finset.univ.sup fun f : s => (j f).2
  refine ⟨n, fun x hx i k => ?_⟩
  have hw : Ideal.span (range P) ≤ RingHom.ker (eval x) := by
    change Ideal.span (range P) = Ideal.span ↑s at he
    rw [he, Ideal.span_le]
    intro q hq
    let f : s := ⟨q,hq⟩
    change eval x f.val = 0
    rw [← hj f]
    exact hx _ _ (Finset.le_sup (f := fun g => (j g).2) (Finset.mem_univ f))
  exact hw (Ideal.subset_span ⟨(i,k),rfl⟩)

end
end SharpLN.Ordinary
