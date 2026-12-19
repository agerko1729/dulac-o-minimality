module

public import SharpLN.OrdinaryPullback
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

/-!
# Universal trajectory tests of bounded degree

Use one extra stationary variable for each coefficient of
the field and the scalar test in a finite basis. The cutoff
of the universal system then works at all specializations.
-/

namespace SharpLN.Ordinary

open MvPolynomial PathPolynomial

noncomputable section

set_option autoImplicit false

variable {σ : Type} [Fintype σ] (D : ℕ)

/-- A finite list spans all tests of a given degree. -/
theorem degree_span : ∃ n, ∃ b : Fin n → MvPolynomial σ ℝ, ∀ p : MvPolynomial σ ℝ,
    p.totalDegree ≤ D → ∃ c : Fin n → ℝ, ∑ i, C (c i) * b i = p := by
  let M := restrictTotalDegree σ ℝ D
  let b := Module.finBasis ℝ M
  refine ⟨_, fun i => (b i).val, fun p hp => ?_⟩
  let x : M := ⟨p, (mem_restrictTotalDegree _ _ _).mpr hp⟩
  refine ⟨fun i => b.repr x i, ?_⟩
  have h := congrArg M.subtype (b.sum_repr x)
  simpa only [map_sum, map_smul, Submodule.subtype_apply, smul_eq_C_mul] using h

def DegreeCutoff (σ : Type) [Fintype σ] (D n : ℕ) : Prop :=
  ∀ (V : PolyField σ) (p : MvPolynomial σ ℝ), (∀ i, (V i).totalDegree ≤ D) →
    p.totalDegree ≤ D → ScalarCutoff V p n

theorem degree_cutoff : ∃ n, DegreeCutoff σ D n := by
  classical
  obtain ⟨r,b,hb⟩ := degree_span (σ := σ) D
  let τ := σ ⊕ (Option σ × Fin r)
  let F : Option σ → MvPolynomial τ ℝ := fun k =>
    ∑ i, X (.inr (k,i)) * rename Sum.inl (b i)
  let V : PolyField τ := Sum.elim (fun i => F (.some i)) (fun _ => 0)
  obtain ⟨n,hn⟩ := exists_cutoff V (fun _ : Unit => F none)
  have hv : ScalarCutoff V (F none) n := fun x hx => hn x (fun _ => hx) ()
  refine ⟨n, fun W p hW hp => ?_⟩
  let A : Option σ → MvPolynomial σ ℝ := fun k => k.elim p W
  have hd (k) : (A k).totalDegree ≤ D := by cases k <;> first | exact hp | exact hW _
  choose c hc using fun k => hb (A k) (hd k)
  let g : τ → MvPolynomial σ ℝ := Sum.elim X (fun u => C (c u.1 u.2))
  have he (k) : (F k).eval₂ C g = A k := by
    unfold F
    rw [eval₂_sum, ← hc k]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval₂_mul, eval₂_X, specialization (g := g) Sum.inl _ id (fun _ => rfl), rename_id_apply]
    rfl
  have hg : Intertwines V W g := by
    rintro (i | i)
    · change diff W (X i) = (F (.some i)).eval₂ C g
      rw [diff_X, he]
      rfl
    · simp [V, g]
  have h := hg.cutoff hv
  rw [he] at h
  exact h

end
end SharpLN.Ordinary
