module

public import PeriodCycles.Triangulation

@[expose] public section

/-!
# The finite pairing on a trivialized fiber

Finite Stokes identities define a unique pairing on the
whole relative singular group. Conversely, any prescribed
pairing agreeing on the finite geometric cycles supplies
the comparison used in the graph theorem.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory CategoryTheory Transport Transport.Flags Chains

namespace Triangulation

variable {X : Type} [TopologicalSpace X] {a n : ℕ} {W : Set (RealSpace a)}
  {B : Bundle (RealSpace a) X} (T : Triangulation B W)

def Integrates (t : RealSpace a) (ht : t ∈ W) (f : Simp T.K n → ℂ) (g : Simp T.K n.pred → ℂ)
    (L : (singular n).obj (B.fiber t) →ₗ[ℂ] ℂ) : Prop :=
  Chains.Integrates T.K T.Z n f g (L.comp ((singular n).map (T.inFiber t ht)).hom)

theorem of_stokes (t : RealSpace a) (ht : t ∈ W) {f : Simp T.K n → ℂ} {g : Simp T.K n.pred → ℂ}
    (h : Stokes T.K T.Z n f g) : ∃! L, T.Integrates t ht f g L := by
  obtain ⟨F,hF,hu⟩ := h.descend (fun _ h' => h'.1) (core_downward _) (core_downward _)
  have := T.fiber_iso t ht n
  let e := asIso ((singular n).map (T.inFiber t ht))
  let L := F.comp e.inv.hom
  have he : L.comp ((singular n).map (T.inFiber t ht)).hom = F := by
    ext v
    exact congrArg F (e.hom_inv_id_apply v)
  refine ⟨L,?_,fun Q hQ => ?_⟩
  · change Chains.Integrates _ _ _ _ _ (L.comp ((singular n).map (T.inFiber t ht)).hom)
    rw [he]; exact hF
  have h' := hu _ hQ
  apply LinearMap.ext
  intro v
  calc
    Q v = Q (e.hom (e.inv v)) := congrArg Q (e.inv_hom_id_apply v).symm
    _ = F (e.inv v) := LinearMap.congr_fun h' _
    _ = L v := rfl

variable {L : Pairing a X} (P : Triangulation L.bundle W)
  (f : RealSpace a → Simp P.K L.dimension → ℂ) (g : RealSpace a → Simp P.K L.dimension.pred → ℂ)

def ComparisonOn : Prop := ∀ t ht, P.Integrates t ht (f t) (g t) (L.value t)

/-- The class map and its spanning property are built
from finite simplicial representatives. -/
def compare {v : Fin (P.count L.dimension) → RealSpace a → ℂ}
    (hv : ∀ i t, t ∈ W → v i t = P.values f g i t) (hf : P.ComparisonOn f g) :
    Comparison L W v := by
  let n := L.dimension
  let e := LinearEquiv.ofInjective (P.coordinates n) (P.coordinates_injective n)
  refine { product := P.product
           cycles := (P.coordinates n).range
           classOf := (P.modelClass n).comp e.symm.toLinearMap
           spanning := (P.modelClass_surjective n).comp e.symm.surjective
           integral := ?_ }
  intro c t ht
  let x := e.symm c
  have h := hf t ht (chain P.K P.Z n x) (matrix_supported _ _) _ (represents_class _ _ _ x)
  have he : P.coordinates n x = c.val := congrArg Subtype.val (e.apply_symm_apply c)
  have hs : pairing (f t) (g t) (chain P.K P.Z n x) = ∑ i, c.val i * v i t := by
    rw [P.sum,he]
    simp only [hv _ _ ht]
  have hr := h.trans hs
  unfold inFiber at hr
  rw [Functor.map_comp] at hr
  exact hr

end Triangulation

end SharpPeriods.Cycles
