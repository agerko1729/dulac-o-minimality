module

public import SharpLN.SmoothBuildStage
public import SharpLN.SmoothChosenPalette
public import SharpLN.SmoothLayerCosts
public import SharpLN.SmoothClipReduction

@[expose] public section

/-!
# Assembling all ages of the clipped arrangement

A polynomial barrier initializes the construction.
Every new age leaves the compact core fixed. The
stage exponent is bounded at the ambient target
dimension independently of the sample.
-/

namespace SharpLN.SmoothSA.Flags

open Set Function FiberDescent Degree Ordinary FlagDirections

noncomputable section

set_option autoImplicit false

variable {m q k D : ℕ} {p : Piece m k} {b η : ℝ}
  {c : Presentation q b η D p} {P : Patch m D} {C : ℕ → Finset (E k)}
  {g : Pol m} {a : ℕ → ℕ → ℕ}

theorem Build.all_stages (h : Build a) (hb : 0 < b) (hq : k ≤ q) (hr : P.r+k=m)
    (hs : P.sourceE ⊆ p.source) (ha : Avoids C) (hw : ∀ j, (C j).card ≤ capacity k (width k j))
    (hd : g.totalDegree ≤ D) (hc : P.Crossing (fun _ : Fin 1 => g))
    (hK : IsCompact (P.source ∩ {x | 0 ≤ MvPolynomial.eval x g})) :
    Stage c P C g k ((D+2)^buildCost a m q) := by
  have ht (n : ℕ) (hn : n ≤ k) : Stage c P C g n ((D+2)^layerCost (a m q) n) := by
    induction n with
    | zero => simpa [layerCost] using initial_stage c P C hd hc
    | succ n ih =>
      have hh := h.next hb hq hr hs ha hw hK (n := n) (by omega)
        (price_up D (layerCost_pos n (a m q))) (ih (by omega))
      exact hh.mono (layerCost_step D n (a m q))
  exact (ht k le_rfl).mono (Nat.pow_le_pow_right (by omega) (layerCost_le (a m q) hq))

def Ready (c : Presentation q b η D p) (P : Patch m D) (s : Finset p.source) (M : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (f : ι → Pol m) (age : ι → ℕ)
    (C : ℕ → Finset (E k)) (l : E k →L[ℝ] ℝ),
    Fintype.card ι ≤ M ∧ (∀ i, (f i).totalDegree ≤ M) ∧ P.Crossing f ∧
    IsCompact (P.source ∩ (Word.root age).closed (values f)) ∧
    (∀ x ∈ s, coords x.val ∈ (Word.root age).face (values f)) ∧
    Layers c P C f age (P.source ∩ (Word.root age).closed (values f)) k ∧
    ∀ n v, v ∈ C n → ‖v‖ = 1 ∧ 1/2 ≤ l v

theorem Build.ready (h : Build a) (c : Presentation q b η D p) (P : Patch m D)
    (hb : 0 < b) (hk : 0 < k) (hq : k ≤ q) (hr : P.r+k=m) (hs : p.source = P.sourceE)
    (hB : Barrier D P.source) (s : Finset p.source) : Ready c P s ((D+2)^buildCost a m q) := by
  classical
  let t := s.image (fun x => coords x.val)
  have ht (x) (hx : x ∈ t) : x ∈ P.source := by
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact (show y.val ∈ P.sourceE from hs ▸ y.prop)
  obtain ⟨g,hd,hc,hK,hg⟩ := P.barrier_level hB (P.compact_span c hs.ge) t ht
  obtain ⟨C,l,ha,hw,hp⟩ := choose_palette hk
  obtain ⟨ι,F,e,f,age,hsize,hdeg,hc',⟨i,hi⟩,hinit,hl⟩ :=
    h.all_stages (c := c) hb hq hr hs.ge ha hw hd hc hK
  let _ := F
  let _ := e
  have he : (Word.root age).closed (values f) = {x | 0 ≤ MvPolynomial.eval x g} := by
    ext x
    rw [Word.root_closed]
    exact ⟨fun hx => by simpa [values,hinit i hi] using hx i hi,
      fun hx j hj => by simpa [values,hinit j hj] using hx⟩
  refine ⟨ι,F,e,f,age,C,l,hsize,hdeg,hc',he.symm ▸ hK,?_,he.symm ▸ hl,hp⟩
  intro x hx
  rw [Arrangement.root_face]
  intro j hj
  change 0 < MvPolynomial.eval (coords x.val) (f j)
  rw [hinit j hj]
  exact hg _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)

end
end SharpLN.SmoothSA.Flags
