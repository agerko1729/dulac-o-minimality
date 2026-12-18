module

public import SharpLN.OrdinaryUniversal
public import SharpLN.OrdinaryTheorem

@[expose] public section

/-!
# Uniformity without a recursive cutoff rate

All dimensions and coefficients with bounded format admit
one common cutoff. The existence of this function via
Noetherianity does not establish primitive recursiveness.
-/

namespace SharpLN.Ordinary

open MvPolynomial PathPolynomial AnnularRecursion Annular

noncomputable section

set_option autoImplicit false

variable {σ τ : Type} [Fintype σ] [Fintype τ] {D n : ℕ}

theorem DegreeCutoff.transfer (h : DegreeCutoff σ D n) (e : τ ≃ σ) : DegreeCutoff τ D n := by
  intro W p hW hp
  let V : PolyField σ := fun i => rename e (W (e.symm i))
  let g : σ → MvPolynomial τ ℝ := fun i => X (e.symm i)
  have he (p : MvPolynomial τ ℝ) : (rename e p).eval₂ C g = p := by
    rw [specialization e p id (by simp [g]), rename_id_apply]
  have hv : Intertwines V W g := by
    intro i
    simp only [V, g, diff_X]
    exact (he _).symm
  have hc := h V (rename e p) (fun i => (totalDegree_rename_le _ _).trans (hW _))
    ((totalDegree_rename_le _ _).trans hp)
  have hw := hv.cutoff hc
  rwa [he] at hw

theorem uniform_jets : ∃ U, JetBound U := by
  classical
  choose j hj using fun D m : ℕ => degree_cutoff (σ := Fin m) D
  refine ⟨fun D => runningMax (j D) D, ?_⟩
  intro σ ι _ D V p hN hd hp x hx i
  have h := (hj D (Fintype.card σ)).transfer (Fintype.equivFin σ) V (p i) hd (hp i)
  exact h.mono (le_runningMax (j D) hN) x (hx i)

theorem uniform_support : ∃ D, SupportBound D := by
  obtain ⟨U,hU⟩ := uniform_jets
  exact ⟨fun B => cutoffDegree B (U (6*B+1)), fun _ _ _ _ _ _ _ _ H => H.supported_of_jets _ hU⟩

theorem estimate_of_ambient {e : ℕ → ℕ} (he : AmbientBound e) : ∃ E, OrdinaryEstimate E := by
  obtain ⟨D,hD⟩ := uniform_support
  exact ⟨localExponent (fun B => cost B (D B)*e B) (fun B => inverseScale B (tolerance B)),
    fun _ _ _ _ h => regular_counts_of_local (local_of_ambient hD he) h⟩

end
end SharpLN.Ordinary
