module

public import SharpLN.OrdinaryCover

@[expose] public section

/-!
# Renumbering a partition with tangent labels

Reindexing the variables preserves the derivatives,
the active labels and the sign budget of their closure.
-/

namespace SharpLN.SmoothSA

open Ordinary MvPolynomial FiberDescent Set Function

noncomputable section

set_option autoImplicit false

variable {σ τ : Type} [Fintype τ] (e : σ ≃ τ)

def reindex : (τ → ℝ) ≃L[ℝ] (σ → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => x ∘ e
    invFun := fun x => x ∘ e.symm
    left_inv := fun _ => funext fun _ => by simp
    right_inv := fun _ => funext fun _ => by simp
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

@[simp] theorem reindex_apply (x : τ → ℝ) (i : σ) : reindex e x i = x (e i) := rfl

@[simp] theorem symm_apply (x : σ → ℝ) (i : τ) : (reindex e).symm x i = x (e.symm i) := rfl

variable (W : PolyField τ)

def relabel : PolyField σ := fun i => rename e.symm (W (e i))

theorem value_relabel (x : τ → ℝ) : value (relabel e W) (reindex e x) = reindex e (value W x) := by
  have he : reindex e x ∘ e.symm = x := by ext; simp
  ext i
  simp [value, relabel, eval_rename, he]

variable [Fintype σ]

private theorem tangent_map {V : PolyField σ} {W : PolyField τ} {S : Set (σ → ℝ)} {T : Set (τ → ℝ)}
    (u : (τ → ℝ) →L[ℝ] (σ → ℝ)) (hm : MapsTo u T S) {x : τ → ℝ}
    (he : value V (u x) = u (value W x)) (ht : Tangent W T x) : Tangent V S (u x) := by
  intro f hf h
  have hd := hf.hasFDerivAt.comp x u.hasFDerivAt
  have hv := ht _ hd.differentiableAt fun _ hy => h _ (hm hy)
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, ← he] at hv
  exact hv

theorem tangent_reindex (S : Set (σ → ℝ)) (x : τ → ℝ) :
    Tangent W (reindex e ⁻¹' S) x ↔ Tangent (relabel e W) S (reindex e x) := by
  refine ⟨tangent_map (reindex e).toContinuousLinearMap (fun _ h => h) (value_relabel e W x),fun ht => ?_⟩
  let u := (reindex e).symm
  have he : MapsTo u S (reindex e ⁻¹' S) := fun _ h => by simpa [u] using h
  have h' : value W (u (reindex e x)) = u (value (relabel e W) (reindex e x)) := by
    simp [u, value_relabel]
  simpa [u] using tangent_map u.toContinuousLinearMap he h' ht

theorem transfer_cover {Z : Set (τ → ℝ)} {D : ℕ}
    (C : TangentCover (relabel e W) ((reindex e).symm ⁻¹' Z)) (h : SignBudget id C.support D) :
    ∃ T : TangentCover W Z, SignBudget id T.support D := by
  let T : TangentCover W Z := {
    count := C.count
    piece := fun i => reindex e ⁻¹' C.piece i
    locClosed := fun i => (C.locClosed i).preimage (reindex e).continuous
    cover := fun x hx => C.cover (reindex e x) (by simpa using hx)
    sub := fun i x hx => by simpa using C.sub i hx
    same := fun i x hx ht y hy => (tangent_reindex e W _ _).mpr
      (C.same i _ hx ((tangent_reindex e W _ _).mp ht) _ hy)
  }
  have he : T.support = reindex e ⁻¹' C.support := by
    unfold TangentCover.support
    rw [show (reindex e : (τ → ℝ) → σ → ℝ) = (reindex e).toHomeomorph from rfl,
      Homeomorph.preimage_closure]
    congr 1
    ext x
    exact exists_congr fun i => and_congr Iff.rfl (tangent_reindex e W _ x)
  refine ⟨T,he.symm ▸ ?_⟩
  exact budget_affine h (fun i => X (e i)) (by simp) fun _ _ => eval_X _

end
end SharpLN.SmoothSA
