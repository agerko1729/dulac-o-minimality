module

public import SharpLN.SmoothMergeLayers
public import SharpLN.SmoothInitialClip

@[expose] public section

/-!
# Stages of a regular cut construction

All later cuts have positive age. They leave the
initial compact region and its interior unchanged.
-/

namespace SharpLN.SmoothSA.Flags

open Set Function FiberDescent Degree Ordinary FlagDirections

noncomputable section

set_option autoImplicit false

variable {m q k D d n : ℕ} {p : Piece m k} {b η : ℝ}
  (c : Presentation q b η D p) (P : Patch m D) (C : ℕ → Finset (E k))

def Stage (g : Pol m) (n d : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (f : ι → Pol m) (age : ι → ℕ),
    Fintype.card ι ≤ d ∧ (∀ i, (f i).totalDegree ≤ d) ∧ P.Crossing f ∧
      (∃ i, age i = 0) ∧ (∀ i, age i = 0 → f i = g) ∧
      Layers c P C f age (P.source ∩ {x | 0 ≤ MvPolynomial.eval x g}) n

theorem initial_stage {g : Pol m} (hd : g.totalDegree ≤ D) (hc : P.Crossing (fun _ : Fin 1 => g)) :
    Stage c P C g 0 (D+2) :=
  ⟨Fin 1,inferInstance,inferInstance,fun _ => g,fun _ => 0,by simp,
    fun _ => hd.trans (by omega),hc,⟨0,rfl⟩,fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

variable {c P C} {g : Pol m} {a : ℕ → ℕ → ℕ}

theorem Stage.mono {e : ℕ} (h : Stage c P C g n d) (he : d ≤ e) : Stage c P C g n e := by
  obtain ⟨ι,F,l,f,t,hh,hd,hc,hi,hg,hu⟩ := h
  exact ⟨ι,F,l,f,t,hh.trans he,fun i => (hd i).trans he,hc,hi,hg,hu⟩

theorem Build.next (h : Build a) (hb : 0 < b) (hq : k ≤ q) (hr : P.r+k=m)
    (hs : P.sourceE ⊆ p.source) (ha : Avoids C)
    (hw : ∀ j, (C j).card ≤ capacity k (width k j))
    (hK : IsCompact (P.source ∩ {x | 0 ≤ MvPolynomial.eval x g}))
    (hn : n < k) (hd : D ≤ d) (ht : Stage c P C g n d) :
    Stage c P C g (n+1) (d+(d+2)^a m q) := by
  obtain ⟨ι,F,l,f,t,hc,hf,hc',⟨i,hi⟩,hg,hu⟩ := ht
  let _ := F
  let _ := l
  obtain ⟨s,hsize,z,hz,hz',hz''⟩ :=
    h c P C hb hq hr hs ha hw hK inter_subset_left n hn f d hd hc hf hc'
  refine ⟨ι ⊕ Fin s,inferInstance,inferInstance,Sum.elim f z,later t n,?_,?_,hz',⟨.inl i,hi⟩,?_,
    hu.merge z hz''⟩
  · simpa only [Fintype.card_sum,Fintype.card_fin] using Nat.add_le_add hc hsize
  · rintro (i | j)
    · exact (hf i).trans (Nat.le_add_right _ _)
    · exact (hz j).trans (Nat.le_add_left _ _)
  · rintro (i | j) he
    · exact hg i he
    · exact (Nat.succ_ne_zero n he).elim

end
end SharpLN.SmoothSA.Flags
