module

public import SharpLN.CompactCellData
import all SharpLN.OrderedWalls

@[expose] public section

/-!
# Compact presentations of sections and bands (§8.2)

The base and the compact support of each wall suffice
to construct the vertical piece and its missing part.
The resulting bounds are uniform in the chosen walls.
-/

namespace SharpLN.Presentation.CompactInduction

open LN Filtration Set Arity

set_option autoImplicit false

noncomputable section

variable {H E U V : ℕ → ℕ} {a b n k : ℕ} {R : Blocks}
variable {B : Set (RealSpace n)} {K L : Compact (n+1)} {f g : RealSpace n → ℝ}

theorem Estimates.graph_piece (h : Estimates R H E U V) (hb : 2 ≤ b)
    (hB : Piece R b a B) (hK : Fits R b a K) (hs : Supports B K f) (hf : ContinuousOn f B)
    (hi : sectionGraph B f ⊆ openBox (n+1)) : Piece R b (iter H a 4) (sectionGraph B f) := by
  let e := left n 1
  let d := iter H a 2
  have had : a ≤ d := iter_le H _ _
  have hex : Exhausted R (sectionGraph B f) d (b^d) := by
    obtain ⟨p,hm,hp,he⟩ := hB.levels
    let q i := compactPull K e (p i)
    have hq (i) := h.pull hb hK (⟨hB.room,hp i⟩ : Fits R b a (p i)) e
    refine ⟨q,?_,fun i => (hq i).budget,?_⟩
    · intro i j hij
      change (q i : Set (RealSpace (n+1))) ⊆ (q j : Set (RealSpace (n+1)))
      simp only [q,coe_compactPull]
      exact fun _ hx => ⟨hx.1,hm hij hx.2⟩
    · rw [← hs,← he]
      simp only [q,coe_compactPull,preimage_iUnion,inter_iUnion]
      rfl
  let A := envelope hi
  have ha : Fits R b d A := ⟨hK.room.trans had,hex.closure _⟩
  let P := compactPull A e hB.gap
  have hp : Fits R b (iter H d 2) P := h.pull hb ha (hB.gap_cost.mono hb had) e
  have he : (P : Set (RealSpace (n+1))) = closure (sectionGraph B f) \ sectionGraph B f := by
    rw [show (P : Set (RealSpace (n+1))) = (A : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' hB.gap
      from coe_compactPull A e hB.gap, hB.gap_eq]
    have hv : closure (sectionGraph B f) ⊆ Fin.init ⁻¹' closure B :=
      closure_minimal (fun _ hz => subset_closure hz.1) (isClosed_closure.preimage CellChart.init_cont)
    ext z
    refine and_congr_right fun hz => ⟨fun hx hg => hx.2 hg.1,fun hn => ⟨hv hz,?_⟩⟩
    exact fun hv => hn ((Set.ext_iff.mp (section_closure hf) z).mp ⟨hz,hv⟩)
  obtain ⟨k,⟨c⟩⟩ := hB.chart
  exact ⟨hp.room,hi,OrderedWalls.section_connected hB.connected hf,⟨k,⟨c.graphChart hf⟩⟩,
    widen_levels hex hb (iter_le H d 2),P,hp,he⟩

theorem Estimates.band_piece (h : Estimates R H E U V) (hb : 2 ≤ b)
    (hB : Piece R b a B) (hK : Fits R b a K) (hL : Fits R b a L)
    (hs : Supports B K f) (ht : Supports B L g) (hf : ContinuousOn f B) (hg : ContinuousOn g B)
    (hbd : ∀ x ∈ B, 0 ≤ f x ∧ g x ≤ 1) (ho : ∀ x ∈ B, f x < g x)
    (hi : band B (some f) (some g) ⊆ openBox (n+1)) :
    Piece R b (iter H a 6) (band B (some f) (some g)) := by
  let d := iter H a 5
  let W := band B (some f) (some g)
  have had : a ≤ d := iter_le H _ _
  have hex : Exhausted R W d (b^d) := by
    obtain ⟨p,hm,hp,he⟩ := hB.levels
    obtain ⟨hm',he'⟩ := band_levels hs ht hbd hm he
    refine ⟨bandLevels K L p,hm',fun i => ?_,he'⟩
    let r : ℝ := 1/(i+1)
    have he := h.inter hb (h.extrude hb hK true r) (h.extrude hb hL false r)
    have hx : Fits R b (iter H a 3) (p i) :=
      (⟨hB.room,hp i⟩ : Fits R b a (p i)).mono hb (iter_le H _ _)
    exact (h.restrict hb he hx).budget
  let A := envelope hi
  have ha : Fits R b d A := ⟨hK.room.trans had, hex.closure _⟩
  let P := product hB.gap (cube 1) ⊔ (Presentation.extrude K false 0 ⊔ Presentation.extrude L true 0)
  have hp : Fits R b d P := by
    have hw := (h.extrude hb hK false 0).join (h.extrude hb hL true 0) H hb
    have hb' := (h.cylinder hb hB.gap_cost).mono hb (iter_mono H a (show 1 ≤ 3 by omega))
    exact (hb'.join hw H hb).mono hb (iter_mono H a (show 4 ≤ 5 by omega))
  have hfit := h.inter hb ha hp
  obtain ⟨k,⟨c⟩⟩ := hB.chart
  refine ⟨hfit.room,hi,bounded_band_connected hB.connected hf hg ho,⟨k+1,⟨?_⟩⟩,
    widen_levels hex hb (grow_le H d),A ⊓ P,hfit,?_⟩
  · exact c.bandChart (by simpa using hf) (by simpa using hg)
  · exact band_gap hs ht hB.gap_eq rfl (envelope_box hi)

/-- Each nonempty member of this cover has the same base. -/
theorem Estimates.ordered_piece (h : Estimates R H E U V) (hb : 2 ≤ b)
    (hB : Piece R b a B) {X : Finset (Compact (n+1))} (W : OrderedWalls B X k)
    (L : Fin k → Compact (n+1)) (hl : ∀ i, Fits R b a (L i))
    (hg : ∀ i, Supports B (L i) (W.height i)) (j : OrderedWalls.Index k)
    (hj : (W.part j).Nonempty) : Piece R b (iter H a 6) (W.part j) ∧
      BasePiece R b (iter H a 6) (W.part j) := by
  classical
  have hi : W.part j ⊆ openBox (n+1) := by
    rw [openBox_strip]; exact fun _ hz => ⟨hB.inside (W.sub j hz).1,(W.sub j hz).2⟩
  have he := (W.projection j).resolve_right hj.ne_empty
  have hc : BasePiece R b (iter H a 6) (W.part j) := by
    change Piece R b (iter H a 6) (Fin.init '' W.part j)
    rw [he]
    exact hB.mono hb (iter_le H a 6)
  refine ⟨?_,hc⟩
  rcases j with j | ⟨i,j⟩
  · have ht : W.interiorSection j := by
      by_contra hh
      simp [OrderedWalls.part,hh] at hj
    simp only [OrderedWalls.part,ite_eq_left ht] at hi ⊢
    exact (h.graph_piece hb hB (hl j) (hg j) (W.continuous j) hi).mono hb
      (iter_mono H a (by omega))
  · have ht : W.consecutive i j := by
      by_contra hh
      simp [OrderedWalls.part,hh] at hj
    simp only [OrderedWalls.part,ite_eq_left ht] at hi ⊢
    exact h.band_piece hb hB (hl i) (hl j) (hg i) (hg j) (W.continuous i) (W.continuous j)
      (fun x hx => ⟨(W.inside i _ hx).1,(W.inside j _ hx).2⟩) ht.1 hi

end

end SharpLN.Presentation.CompactInduction
