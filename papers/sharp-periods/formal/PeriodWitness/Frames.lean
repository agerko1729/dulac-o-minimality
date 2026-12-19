module

public import PeriodWitness.Parameters
public import PeriodLogic.Arrays

@[expose] public section

/-!
# A simultaneous degree-bounded polynomial description of a gauge
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart

variable {n a k r l b s : ℕ}

theorem labels_large (s : ℕ) : 4*s+4*s^2+4*s^3 ≤ labels s := by
  unfold labels
  ring_nf
  omega

abbrev GaugeIndex (n r l : ℕ) := ((Fin l × Fin r) ⊕ (Fin n × Fin l × Fin l)) × Bool

theorem gauge_count (hn : n ≤ s) (hr : r ≤ s) (hl : l ≤ s) :
    Fintype.card (GaugeIndex n r l) ≤ labels s := by
  simp only [GaugeIndex,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
  calc
    _ ≤ (s*s+s*(s*s))*2 := by gcongr
    _ ≤ 4*s+4*s^2+4*s^3 := by ring_nf; omega
    _ ≤ _ := labels_large s

theorem recover_count (hr : r ≤ s) (hl : l ≤ s) : Fintype.card (Fin r × Fin l) ≤ labels s := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  apply le_trans (Nat.mul_le_mul hr hl)
  exact (show s*s ≤ 4*s+4*s^2+4*s^3 by ring_nf; omega).trans (labels_large s)

abbrev Frame (n a r l : ℕ) := GaugeIndex n r l → CPoly (n+a)

def frame (G : Gauge n a r l) : Frame n a r l := fun i =>
  let f := i.1.elim (fun z => G.rows z.1 z.2) (fun z => G.left z.1 z.2.1 z.2.2)
  cond i.2 f.num f.den

def buildGauge (p : Frame n a r l) (v : Fin r × Fin l → ℂ) : Gauge n a r l where
  rows t q := ⟨p (.inl (t,q),true), p (.inl (t,q),false)⟩
  left i t q := ⟨p (.inr (i,t,q),true),p (.inr (i,t,q),false)⟩
  recover t q := v (t,q)

theorem frame_degree {G : Gauge n a r l} (h : G.degree s) : Logic.degree (frame G) s := by
  rintro ⟨(⟨t,q⟩ | ⟨i,t,q⟩), ( _ | _ )⟩
  · exact (h.1 t q).2
  · exact (h.1 t q).1
  · exact (h.2 i t q).2
  · exact (h.2 i t q).1

theorem build_degree {p : Frame n a r l} (h : Logic.degree p s) (v : Fin r × Fin l → ℂ) :
    (buildGauge p v).degree s :=
  ⟨fun t q => ⟨h (.inl (t,q),true),h (.inl (t,q),false)⟩,
    fun i t q => ⟨h (.inr (i,t,q),true),h (.inr (i,t,q),false)⟩⟩

theorem build_gauge (G : Gauge n a r l) :
    buildGauge (frame G) (fun z => G.recover z.1 z.2) = G := rfl

theorem build_terms (h : Room b s) (hr : r ≤ s) (hl : l ≤ s)
    {p : RealSpace k → Frame n a r l} {v : RealSpace k → Fin r × Fin l → ℂ}
    (hp : ∀ i, PolyTerm b s 0 (fun x => p x i)) (hv : ∀ i, Name (fun x => v x i)) :
    GaugeTerms b s (fun x => buildGauge (p x) (v x)) :=
  ⟨hr,hl,fun t q => ⟨hp (.inl (t,q),true),hp (.inl (t,q),false)⟩,
    fun i t q => ⟨hp (.inr (i,t,q),true),hp (.inr (i,t,q),false)⟩,fun t q => (hv (t,q)).term h.two⟩

end SharpPeriods.Witness
