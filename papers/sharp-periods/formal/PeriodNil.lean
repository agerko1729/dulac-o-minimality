module

public import PeriodNil.GKZ

@[expose] public section

/-!
# Global nilpotence from the polynomial GKZ laws
-/

namespace SharpPeriods.Nil

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

structure Claims : Prop where
  uniform : ∀ (m d l : ℕ) (D : Flat.Volume.Sys m d l) (s : Finset (Flat.Volume.J m d l)),
    GKZ.Laws D s → Nonempty (UniformModel (den D) (num D))
  principal : ∀ (m d l : ℕ) (D : Flat.Volume.Sys m d l) (s : Finset (Flat.Volume.J m d l)),
    GKZ.Laws D s → Nonempty (Horizontal.Principal.NilModel (Bridge.extend _ D.den)
      (fun i a b => Bridge.extend _ (D.num i a b)))

theorem verified : Claims :=
  ⟨fun _ _ _ _ _ h => uniform_of_gkz h,fun _ _ _ _ _ h => of_gkz h⟩

end
end SharpPeriods.Nil
