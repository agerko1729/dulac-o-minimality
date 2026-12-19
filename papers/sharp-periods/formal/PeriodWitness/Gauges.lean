module

public import PeriodWitness.Frames

@[expose] public section

/-!
# Quantifying a gauge and its constant recovery matrix
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart

variable {n a k r l b s d : ℕ}

theorem exists_gauge (h : Room b s) (hn : n+a ≤ s) (hr : r ≤ s) (hl : l ≤ s)
    {P : RealSpace k → Gauge n a r l → Prop}
    (hp : ∀ {m} (u : Fin k → Fin m) (G : RealSpace m → Gauge n a r l),
      GaugeTerms b s G → Says b d (fun x => P (x ∘ u) (G x))) :
    Says b (d+2) (fun x => ∃ G, G.degree s ∧ P x G) := by
  have ht : Says b (d+2) (fun x =>
      ∃ p : Frame n a r l, Logic.degree p s ∧ ∃ v, P x (buildGauge p v)) := by
    apply Says.polys h (gauge_count (show n ≤ s by omega) hr hl) (fun _ => hn)
    intro m r p he
    apply Says.complexes ((recover_count hr hl).trans h.labels_le)
    intro t u v hv
    exact hp (u ∘ r) (fun x => buildGauge (p (x ∘ u)) (v x))
      (build_terms h hr hl (fun i => (he i).reindex u) hv)
  refine ht.iff fun x => ?_
  constructor
  · rintro ⟨p,hd,v,hc⟩
    exact ⟨_,build_degree hd v,hc⟩
  · rintro ⟨G,hG,hc⟩
    exact ⟨frame G,frame_degree hG,fun z => G.recover z.1 z.2,hc⟩

end SharpPeriods.Witness
