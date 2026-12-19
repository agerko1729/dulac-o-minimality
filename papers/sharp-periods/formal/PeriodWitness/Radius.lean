module

public import PeriodWitness.Parameters

@[expose] public section

/-!
# Quantifying the center, both radii and the scale
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart

variable {n a k b s d : ℕ}

def ballData (c : Space (n+a)) (v : Fin 3 → ℂ) : Neighborhood n a :=
  ⟨c,(v 0).re,(v 1).re,(v 2).re⟩

theorem ballData_exists (V : Neighborhood n a) : ∃ c v, ballData c v = V :=
  ⟨V.center,![(V.outer : ℂ),V.radius,V.scale],rfl⟩

theorem exists_ball (h : Room b s) (hn : n+a ≤ s) {P : RealSpace k → Neighborhood n a → Prop}
    (hp : ∀ {m} (u : Fin k → Fin m) (V : RealSpace m → Neighborhood n a),
      BallTerms b V → Says b d (fun x => P (x ∘ u) (V x))) :
    Says b (d+2) (fun x => ∃ V, P x V) := by
  have ht : Says b (d+2) (fun x => ∃ c v, P x (ballData c v)) := by
    apply Says.complexes (h.fin hn)
    intro m r c hc
    apply Says.complexes (by simp only [Fintype.card_fin]; have := h.base; omega)
    intro t u v hv
    let V : RealSpace t → Neighborhood n a := fun x => ballData (c (x ∘ u)) (v x)
    exact hp (u ∘ r) V ⟨(Coordinates.of_name hc h.two).reindex u,
      (hv 0).re.term h.two,(hv 1).re.term h.two,(hv 2).re.term h.two⟩
  refine ht.iff fun x => ?_
  constructor
  · rintro ⟨c,v,hc⟩
    exact ⟨_,hc⟩
  · rintro ⟨V,hV⟩
    obtain ⟨c,v,rfl⟩ := ballData_exists V
    exact ⟨c,v,hV⟩

end SharpPeriods.Witness
