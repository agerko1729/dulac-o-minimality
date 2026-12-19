module

public import SharpPfaffian.Uniform.Operations
public import SharpLN.LiftPieces
public import SharpLN.OrderedCover
import all SharpLN.OrderedWalls

@[expose] public section

/-!
# Costs for coordinate lifts, sections and bands

The four to six construction steps are those of `LiftPieces`
and `OpenPieces`. Only the bases of their degree estimates vary.
-/

namespace SharpLN.Uniform

open LN Filtration Set Presentation Presentation.Arity
open Presentation.CompactInduction (envelope envelope_box project_lift_strip uniformOn)

set_option autoImplicit false

noncomputable section

section Lift

variable {U H : ℕ → ℕ} {f b n k : ℕ} {R : Blocks}
variable {B : Set (RealSpace n)} {T : Set (RealSpace k)}

theorem Estimates.lift (h : Estimates R U H) (hb : 2 ≤ b) (c : CellChart B k)
    (hB : B ⊆ openBox n) {K : Compact n} (hK : Fits R H b f K) (hs : c.BackedBy K)
    (ht : T ⊆ project c.index '' B) (hp : Piece R H b f T) :
    Piece R H b (iter U f 4) (c.lift T) := by
  let g := iter U f 2
  have hfg : f ≤ g := iter_le U f 2
  have hh := grow_large U f
  have h₁ : f+f ≤ g :=
    le_trans (show f+f ≤ grow U f by omega) (grow_le U _)
  have hv : c.lift T ⊆ openBox n := fun _ hx => hB hx.1
  have hconn : IsConnected (c.lift T) := by
    rw [c.lift_eq_image ht]
    exact hp.connected.image _ (c.continuous.mono ht)
  obtain ⟨l,⟨a⟩⟩ := hp.chart
  have hlevels : Exhausted R (c.lift T) g (size H b g) := by
    obtain ⟨p,hm,hp,he⟩ := c.lift_exhausted hs ht h.source hK.budget hp.levels
    exact ⟨p,hm,fun i => family_mono h₁ (h.pullback_cost hb f) (hp i),he⟩
  have houter : Fits R H b g (envelope hv) := ⟨hK.room.trans hfg,hlevels.closure _⟩
  let W := compactPull (envelope hv) c.index hp.gap
  have hmiss : (W : Set (RealSpace n)) = closure (c.lift T) \ c.lift T :=
    c.lift_gap hs ht rfl hp.gap_eq
  have hfit : Fits R H b (iter U g 2) W := h.pull hb houter (fits_mono hp.gap_cost h.monoH hb hfg) _
  exact ⟨hfit.room,hv,hconn,⟨l,⟨c.compose a ht⟩⟩,
    increase_levels h.monoH hlevels hb (iter_le U g 2),W,hfit,hmiss⟩

theorem Estimates.lift_strip (h : Estimates R U H) (hb : 2 ≤ b) (c : CellChart B k)
    (hB : Piece R H b f B) {P : Set (RealSpace (k+1))}
    (hP : P ⊆ stripOver (project c.index '' B)) (hp : Piece R H b f P) (hq : BasePiece R H b f P) :
    Piece R H b (iter U f 5) (c.stripChart.lift P) ∧ BasePiece R H b (iter U f 5) (c.stripChart.lift P) := by
  have ht : Fin.init '' P ⊆ project c.index '' B := by rintro _ ⟨z,hz,rfl⟩; exact (hP hz).1
  have hs := c.backedBy_closure hB.outer_eq
  have hi : stripOver B ⊆ openBox (n+1) := by
    rw [openBox_strip]; exact fun _ hz => ⟨hB.inside hz.1,hz.2⟩
  have hl : P ⊆ project c.stripChart.index '' stripOver B := by
    change P ⊆ project c.extendIndex '' stripOver B
    rwa [c.project_strip]
  constructor
  · exact h.lift hb c.stripChart hi (h.cylinder hb hB.outer_cost)
      (c.backedBy_strip hs) hl (piece_mono hp h.monoH hb (grow_le U f))
  · change Piece R H b (iter U f 5) (Fin.init '' c.stripChart.lift P)
    rw [project_lift_strip c hP]
    exact piece_mono (h.lift hb c hB.inside hB.outer_cost hs ht hq) h.monoH hb (iter_mono U f (by omega))

end Lift

section Graph

variable {U H : ℕ → ℕ} {a b n k : ℕ} {R : Blocks}
variable {B : Set (RealSpace n)} {K L : Compact (n+1)} {f g : RealSpace n → ℝ}

theorem Estimates.graph_piece (h : Estimates R U H) (hb : 2 ≤ b)
    (hB : Piece R H b a B) (hK : Fits R H b a K) (hs : Supports B K f) (hf : ContinuousOn f B)
    (hi : sectionGraph B f ⊆ openBox (n+1)) : Piece R H b (iter U a 4) (sectionGraph B f) := by
  let e := left n 1
  let d := iter U a 2
  have had : a ≤ d := iter_le U _ _
  have hex : Exhausted R (sectionGraph B f) d (size H b d) := by
    obtain ⟨p,hm,hp,he⟩ := hB.levels
    let q i := compactPull K e (p i)
    have hq (i) := h.pull hb hK (⟨hB.room,hp i⟩ : Fits R H b a (p i)) e
    refine ⟨q,?_,fun i => (hq i).budget,?_⟩
    · intro i j hij
      change (q i : Set (RealSpace (n+1))) ⊆ (q j : Set (RealSpace (n+1)))
      simp only [q,coe_compactPull]
      exact fun _ hx => ⟨hx.1,hm hij hx.2⟩
    · rw [← hs,← he]
      simp only [q,coe_compactPull,preimage_iUnion,inter_iUnion]
      rfl
  let A := envelope hi
  have ha : Fits R H b d A := ⟨hK.room.trans had,hex.closure _⟩
  let P := compactPull A e hB.gap
  have hp : Fits R H b (iter U d 2) P := h.pull hb ha (fits_mono hB.gap_cost h.monoH hb had) e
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
    increase_levels h.monoH hex hb (iter_le U d 2),P,hp,he⟩

theorem Estimates.band_piece (h : Estimates R U H) (hb : 2 ≤ b)
    (hB : Piece R H b a B) (hK : Fits R H b a K) (hL : Fits R H b a L)
    (hs : Supports B K f) (ht : Supports B L g) (hf : ContinuousOn f B) (hg : ContinuousOn g B)
    (hbd : ∀ x ∈ B, 0 ≤ f x ∧ g x ≤ 1) (ho : ∀ x ∈ B, f x < g x)
    (hi : band B (some f) (some g) ⊆ openBox (n+1)) :
    Piece R H b (iter U a 6) (band B (some f) (some g)) := by
  let d := iter U a 5
  let W := band B (some f) (some g)
  have had : a ≤ d := iter_le U _ _
  have hex : Exhausted R W d (size H b d) := by
    obtain ⟨p,hm,hp,he⟩ := hB.levels
    obtain ⟨hm',he'⟩ := band_levels hs ht hbd hm he
    refine ⟨bandLevels K L p,hm',fun i => ?_,he'⟩
    let r : ℝ := 1/(i+1)
    have he := h.inter hb (h.extrude hb hK true r) (h.extrude hb hL false r)
    have hx : Fits R H b (iter U a 3) (p i) :=
      fits_mono (⟨hB.room,hp i⟩ : Fits R H b a (p i)) h.monoH hb (iter_le U _ _)
    exact (h.restrict hb he hx).budget
  let A := envelope hi
  have ha : Fits R H b d A := ⟨hK.room.trans had, hex.closure _⟩
  let P := product hB.gap (cube 1) ⊔ (Presentation.extrude K false 0 ⊔ Presentation.extrude L true 0)
  have hp : Fits R H b d P := by
    have hw := join_fit (h.extrude hb hK false 0) (h.extrude hb hL true 0) h.monoH U hb
    have hb' := fits_mono (h.cylinder hb hB.gap_cost) h.monoH hb (iter_mono U a (show 1 ≤ 3 by omega))
    exact fits_mono (join_fit hb' hw h.monoH U hb) h.monoH hb (iter_mono U a (show 4 ≤ 5 by omega))
  have hfit := h.inter hb ha hp
  obtain ⟨k,⟨c⟩⟩ := hB.chart
  refine ⟨hfit.room,hi,bounded_band_connected hB.connected hf hg ho,⟨k+1,⟨?_⟩⟩,
    increase_levels h.monoH hex hb (grow_le U d),A ⊓ P,hfit,?_⟩
  · exact c.bandChart (by simpa using hf) (by simpa using hg)
  · exact band_gap hs ht hB.gap_eq rfl (envelope_box hi)

/-- Each nonempty member of this cover has the same base. -/
theorem Estimates.ordered_piece (h : Estimates R U H) (hb : 2 ≤ b)
    (hB : Piece R H b a B) {X : Finset (Compact (n+1))} (W : OrderedWalls B X k)
    (L : Fin k → Compact (n+1)) (hl : ∀ i, Fits R H b a (L i))
    (hg : ∀ i, Supports B (L i) (W.height i)) (j : OrderedWalls.Index k)
    (hj : (W.part j).Nonempty) : Piece R H b (iter U a 6) (W.part j) ∧
      BasePiece R H b (iter U a 6) (W.part j) := by
  classical
  have hi : W.part j ⊆ openBox (n+1) := by
    rw [openBox_strip]; exact fun _ hz => ⟨hB.inside (W.sub j hz).1,(W.sub j hz).2⟩
  have he := (W.projection j).resolve_right hj.ne_empty
  have hc : BasePiece R H b (iter U a 6) (W.part j) := by
    change Piece R H b (iter U a 6) (Fin.init '' W.part j)
    rw [he]
    exact piece_mono hB h.monoH hb (iter_le U a 6)
  refine ⟨?_,hc⟩
  rcases j with j | ⟨i,j⟩
  · have ht : W.interiorSection j := by
      by_contra hh
      simp [OrderedWalls.part,hh] at hj
    simp only [OrderedWalls.part,ite_eq_left ht] at hi ⊢
    exact piece_mono (h.graph_piece hb hB (hl j) (hg j) (W.continuous j) hi) h.monoH hb
      (iter_mono U a (by omega))
  · have ht : W.consecutive i j := by
      by_contra hh
      simp [OrderedWalls.part,hh] at hj
    simp only [OrderedWalls.part,ite_eq_left ht] at hi ⊢
    exact h.band_piece hb hB (hl i) (hl j) (hg i) (hg j) (W.continuous i) (W.continuous j)
      (fun x hx => ⟨(W.inside i _ hx).1,(W.inside j _ hx).2⟩) ht.1 hi

end Graph

variable {U H : ℕ → ℕ} {f g b n : ℕ} {R : Blocks}
variable {A B : Set (RealSpace n)} {X : Finset (Compact (n+1))}

theorem Estimates.ordered_cover (h : Estimates R U H) (hb : 2 ≤ b)
    (hB : Piece R H b g B) (M : WallArray R H b f X A) (hfg : f ≤ g) (hBA : B ⊆ A)
    (ht : ∀ i j, uniformOn B (wallTest (M.support i) (M.support j)))
    (hx : ∀ i K, K ∈ X → uniformOn B (wallTest (M.support i) K)) :
    Nonempty (Cover R H b (iter U g 6) X (stripOver B)) := by
  classical
  obtain ⟨i,hi⟩ := M.bottom
  obtain ⟨j,hj⟩ := M.top
  let W := orderWalls hB.connected hBA M.height M.support M.continuous M.graph
    (fun i x hx => M.bounds i x (hBA hx))
    ⟨i,fun x _ => congrFun hi x⟩ ⟨j,fun x _ => congrFun hj x⟩ ht hx M.edges
  let I := {j : OrderedWalls.Index M.m // (W.part j).Nonempty}
  have hc : Fintype.card I ≤ size H b (iter U g 6) := by
    have hm : Fintype.card I ≤ M.m+M.m*M.m := by
      simpa [OrderedWalls.Index] using Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective
    have hm' := M.count.trans (size_mono h.monoH hb hfg)
    have h₁ := Nat.mul_le_mul hm' hm'
    have hpos : 0 < size H b g := pow_pos (by have := radix_large hb H g; omega) _
    have h₂ := Nat.le_mul_of_pos_right (size H b g) hpos
    have h₃ := square h.monoH hb U g
    have h₄ : size H b (grow U g) ≤ size H b (iter U g 6) :=
      size_mono h.monoH hb (iter_mono U g (show 1 ≤ 6 by omega))
    omega
  have hp (j : I) := h.ordered_piece hb hB W M.support (fun i => fits_mono (M.fits i) h.monoH hb hfg)
    (fun i => (M.graph i).mono hBA) j.val j.property
  refine ⟨.ofIndex hc (fun j : I => W.part j) (fun j => (hp j).1) (fun j => (hp j).2)
    ?_ (fun j _ hj => W.compatible hB.connected (hB.inside.trans (openBox_sub _)) j.val hj)⟩
  intro z hz
  obtain ⟨i,hi⟩ := W.covers hz
  exact ⟨⟨i,z,hi⟩,hi⟩

end

end SharpLN.Uniform
