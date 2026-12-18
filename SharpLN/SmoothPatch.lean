module

public import SharpLN.SmoothSelection
public import SharpLN.SmoothRows
public import SharpLN.OrdinaryPieces

@[expose] public section

/-!
# The full-rank condition on a smooth subpiece

Every direction in the common kernel of the patch
equations is a possible tangent direction of the original
set. The polynomial matrix is therefore injective there.
-/

namespace SharpLN.SmoothSA.Patch

open FiberDescent Set Function Ordinary

noncomputable section

set_option autoImplicit false

variable {m q D k : ℕ} (S : Patch m D)

def sourceE := coords ⁻¹' S.source

theorem sourceE_cost : SignBudget coords S.sourceE D := by
  obtain ⟨p,hn,hd,he⟩ := S.cost
  exact ⟨p,hn,hd,fun x y h => he _ _ h⟩

theorem sourceE_locClosed : IsLocallyClosed S.sourceE :=
  S.locClosed.preimage (EuclideanSpace.equiv (Fin m) ℝ).continuous

theorem possible {U : Set (E m)} (hs : S.sourceE ⊆ U) {x v : E m}
    (hx : x ∈ S.sourceE) (hv : fderiv ℝ (level S.polys) x v = 0) : Possible U x v := by
  intro f hf he
  let e := (EuclideanSpace.equiv (Fin m) ℝ).symm
  have h (x : E m) : e (coords x) = x := rfl
  have hd := ((h x).symm ▸ hf.hasFDerivAt).comp (coords x) e.hasFDerivAt
  have hp := S.annihilates hx (show coords v ∈ S.plane (coords x) from (level_deriv _ x v).symm.trans hv)
    hd.differentiableAt (fun y hy => he _ (hs (show e y ∈ S.sourceE from hy)))
  rw [hd.fderiv] at hp
  exact hp

theorem rank_E {x : E m} (hx : x ∈ S.sourceE) : Surjective (fderiv ℝ (level S.polys) x) := by
  intro v
  obtain ⟨u,hu⟩ := S.rank _ hx v
  exact ⟨(EuclideanSpace.equiv (Fin m) ℝ).symm u,(level_deriv _ _ _).trans hu⟩

theorem projections {U : Set (E m)} {P : Bundle m q} (hr : FullRank P U) (hs : S.sourceE ⊆ U)
    (hk : S.r+k=m) {x : E m} (hx : x ∈ S.sourceE) :
    k ≤ q ∧ ∃ s : Fin k → Fin q, Injective (completeD S.polys P s x) :=
  complete_rank _ _ (S.rank_E hx) (fun v hv => hr x (hs hx) v (S.possible hs hx hv)) hk

end
end SharpLN.SmoothSA.Patch
