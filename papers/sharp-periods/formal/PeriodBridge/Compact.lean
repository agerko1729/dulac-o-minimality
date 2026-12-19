module

public import PeriodBridge.Output
public import PeriodFlat.Volume

@[expose] public section

/-!
# Analyticity and graph estimates for actual volumes

The estimate on a fixed compact sign set works simultaneously
for all differentiable solutions and rational output rows of
bounded degree. The complex horizontal germs require flatness.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Bridge

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Set SharpPeriods.Horizontal SharpLN

variable {n r a b m d l : ℕ} (D : Data n r) {U K : Set (RealSpace n)}

theorem compact (ho : IsOpen U) (hK : IsCompact K) (hsub : K ⊆ U)
    (hs : FiberDescent.SignBudget id K a) (hu : U ⊆ D.regular) (hb : D.den.totalDegree ≤ b) :
    ∃ F E, ∀ (f : RealSpace n → RealSpace r) (L : Fin r → RPoly n) (w : RealSpace n → ℝ),
      D.Solution U f → (∀ i, (L i).totalDegree ≤ b) → Evaluates D U f L w →
        Psi (n+1) (Volumes.graph K w) F E := by
  have hr (x) (hx : x ∈ K) : (rational D).regular (liftReal x) :=
    fun _ _ _ => (base_real D x).mpr (hu (hsub hx))
  obtain ⟨F, E, he⟩ := (rational D).compact_cost ho hK hsub hs hr 1 b
  refine ⟨F+(n+1), E+2, fun f L w hf hl hw => ?_⟩
  have hk : Evaluates D K f L w := fun x hx => hw x (hsub hx)
  exact scalar_cost hb hl hk (hsub.trans hu)
    (he _ _ (pair_regular hb hl (hsub.trans hu)) (interior_solves hf))

open Volumes Flat.Volume

abbrev weight (m d l : ℕ) (x : RealSpace (arity m d l)) :=
  approximation (decode (m := m) (d := d) (l := l) x)

def AnalyticVolumes : Prop :=
  ∀ m d l, 0 < d →
    ∃ (D : Sys m d l) (s : Finset (J m d l)) (L : Values m d l),
      Certified D s L ∧
      (∀ x ∈ interior D, Germ D (Flat.cut s moments) L (weight m d l) x) ∧
      AnalyticOnNhd ℝ (weight m d l) (interior D) ∧
      ∀ (K : Set (RealSpace (arity m d l))) a, IsCompact K → K ⊆ interior D →
        FiberDescent.SignBudget id K a → ∃ F E, Psi _ (Volumes.graph K (weight m d l)) F E

theorem analytic_volumes : AnalyticVolumes := by
  intro m d l hd
  obtain ⟨_, D, s, L, h⟩ := flat_volume m d l hd
  have hg (x) (hx : x ∈ interior D) :=
    germ h.solution h.opens h.flat (L := L) (w := weight m d l) h.identity hx
  refine ⟨D, s, L, h, hg, fun x hx => (hg x hx).analytic, fun K a hK hk hs => ?_⟩
  have hb : D.den.totalDegree ≤ l+1+finalSize m d l :=
    h.degree.1.trans (Nat.le_add_left _ _)
  obtain ⟨F, E, he⟩ := compact D h.opens hK hk hs h.solution.valid hb
  exact ⟨F, E, he _ _ _ h.solution h.outputs h.identity⟩

end SharpPeriods.Bridge
