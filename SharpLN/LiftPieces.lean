module

public import SharpLN.CompactCellData
public import SharpLN.LiftCompacts

@[expose] public section

/-!
# Bounds for lifting along a cell chart (§8.3)

Lift a compact exhaustion inside the fixed enclosing
support. The missing part lifts by one more restricted
inverse image. For extended charts the base lifts by
the original chart.
-/

namespace SharpLN.Presentation.CompactInduction

open LN Filtration Set Arity

set_option autoImplicit false

noncomputable section

variable {H E U V : ℕ → ℕ} {f b n k : ℕ} {R : Blocks}
variable {B : Set (RealSpace n)} {T : Set (RealSpace k)}

theorem Estimates.lift (h : Estimates R H E U V) (hb : 2 ≤ b) (c : CellChart B k)
    (hB : B ⊆ openBox n) {K : Compact n} (hK : Fits R b f K) (hs : c.BackedBy K)
    (ht : T ⊆ project c.index '' B) (hp : Piece R b f T) :
    Piece R b (iter H f 4) (c.lift T) := by
  let g := iter H f 2
  have hfg : f ≤ g := iter_le H f 2
  have hh := grow_large H f
  have h₁ : f+f ≤ g :=
    le_trans (show f+f ≤ grow H f by omega) (grow_le H _)
  have hv : c.lift T ⊆ openBox n := fun _ hx => hB hx.1
  have hconn : IsConnected (c.lift T) := by
    rw [c.lift_eq_image ht]
    exact hp.connected.image _ (c.continuous.mono ht)
  obtain ⟨l,⟨a⟩⟩ := hp.chart
  have hlevels : Exhausted R (c.lift T) g (b^g) := by
    obtain ⟨p,hm,hp,he⟩ := c.lift_exhausted hs ht h.source hK.budget hp.levels
    exact ⟨p,hm,fun i => family_mono h₁ (h.toMajorant.pullback hb f) (hp i),he⟩
  have houter : Fits R b g (envelope hv) := ⟨hK.room.trans hfg,hlevels.closure _⟩
  let W := compactPull (envelope hv) c.index hp.gap
  have hmiss : (W : Set (RealSpace n)) = closure (c.lift T) \ c.lift T :=
    c.lift_gap hs ht rfl hp.gap_eq
  have hfit : Fits R b (iter H g 2) W := h.pull hb houter (hp.gap_cost.mono hb hfg) _
  exact ⟨hfit.room,hv,hconn,⟨l,⟨c.compose a ht⟩⟩,
    widen_levels hlevels hb (iter_le H g 2),W,hfit,hmiss⟩

theorem project_lift_strip (c : CellChart B k) {P : Set (RealSpace (k+1))}
    (hP : P ⊆ stripOver (project c.index '' B)) :
    Fin.init '' c.stripChart.lift P = c.lift (Fin.init '' P) := by
  ext x
  constructor
  · rintro ⟨z,⟨hz,hm⟩,rfl⟩
    refine ⟨hz.1,project c.extendIndex z,hm,?_⟩
    rw [c.extendIndex_eq,Fin.init_snoc]
  · rintro ⟨hx,y,hy,he⟩
    let t := y (Fin.last k)
    have hh : t ∈ Ioo 0 1 := (hP hy).2
    refine ⟨Fin.snoc x t,⟨by simpa [stripOver,hx] using hh,?_⟩,Fin.init_snoc _ _⟩
    change project c.extendIndex (Fin.snoc x t) ∈ P
    rw [c.extendIndex_snoc, ← he, Fin.snoc_init_self]
    exact hy

theorem Estimates.lift_strip (h : Estimates R H E U V) (hb : 2 ≤ b) (c : CellChart B k)
    (hB : Piece R b f B) {P : Set (RealSpace (k+1))}
    (hP : P ⊆ stripOver (project c.index '' B)) (hp : Piece R b f P) (hq : BasePiece R b f P) :
    Piece R b (iter H f 5) (c.stripChart.lift P) ∧ BasePiece R b (iter H f 5) (c.stripChart.lift P) := by
  have ht : Fin.init '' P ⊆ project c.index '' B := by rintro _ ⟨z,hz,rfl⟩; exact (hP hz).1
  have hs := c.backedBy_closure hB.outer_eq
  have hi : stripOver B ⊆ openBox (n+1) := by
    rw [openBox_strip]; exact fun _ hz => ⟨hB.inside hz.1,hz.2⟩
  have hl : P ⊆ project c.stripChart.index '' stripOver B := by
    change P ⊆ project c.extendIndex '' stripOver B
    rwa [c.project_strip]
  constructor
  · exact h.lift hb c.stripChart hi (h.cylinder hb hB.outer_cost)
      (c.backedBy_strip hs) hl (hp.mono hb (grow_le H f))
  · change Piece R b (iter H f 5) (Fin.init '' c.stripChart.lift P)
    rw [project_lift_strip c hP]
    exact (h.lift hb c hB.inside hB.outer_cost hs ht hq).mono hb (iter_mono H f (by omega))

end

end SharpLN.Presentation.CompactInduction
