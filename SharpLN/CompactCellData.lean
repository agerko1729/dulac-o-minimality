module

public import SharpLN.CompactBounds
public import SharpLN.BandLevels
public import SharpLN.CellLifting
public import SharpLN.CellFrontier

@[expose] public section

/-!
# Pieces of a compact cover (§8)

Each piece has a coordinate chart, a compact exhaustion,
and a compact presentation of its missing frontier.
Definability in the original language is not assumed.
-/

namespace SharpLN.Presentation.CompactInduction

open LN Filtration Set Arity

set_option autoImplicit false

noncomputable section

variable {H E U V : ℕ → ℕ} {f g b n k : ℕ} {R : Blocks} {B : Set (RealSpace n)}

def envelope (hs : B ⊆ openBox n) : Compact n :=
  ⟨closure B,isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal (hs.trans (openBox_sub n)) isClosed_Icc)⟩

theorem envelope_box (hs : B ⊆ openBox n) : (envelope hs : Set (RealSpace n)) ⊆ Icc 0 1 :=
  closure_minimal (hs.trans (openBox_sub n)) isClosed_Icc

theorem widen_levels (h : Exhausted R B f (b^f)) (hb : 2 ≤ b) (hf : f ≤ g) :
    Exhausted R B g (b^g) := by
  obtain ⟨p,hm,hp,he⟩ := h
  exact ⟨p,hm,fun i => family_mono hf (power_le hb hf) (hp i),he⟩

structure Piece (R : Blocks) (b f : ℕ) (B : Set (RealSpace n)) : Prop where
  room : n+2 ≤ f
  inside : B ⊆ openBox n
  connected : IsConnected B
  chart : ∃ k, Nonempty (CellChart B k)
  levels : Exhausted R B f (b^f)
  missing : ∃ K : Compact n, Fits R b f K ∧ (K : Set (RealSpace n)) = closure B \ B

namespace Piece

variable (h : Piece R b f B)

def outer := envelope h.inside

def gap := h.missing.choose

theorem outer_eq : (h.outer : Set (RealSpace n)) = closure B := rfl

theorem gap_eq : (h.gap : Set (RealSpace n)) = closure B \ B := h.missing.choose_spec.2

theorem outer_cost : Fits R b f h.outer := ⟨h.room,h.levels.closure h.outer.isCompact⟩

theorem gap_cost : Fits R b f h.gap := h.missing.choose_spec.1

theorem difference : B = (h.outer : Set (RealSpace n)) \ h.gap := by
  rw [outer_eq,gap_eq]
  ext x
  exact ⟨fun hx => ⟨subset_closure hx,fun hn => hn.2 hx⟩,
    fun hx => by_contra fun hn => hx.2 ⟨hx.1,hn⟩⟩

include h

theorem mono (hb : 2 ≤ b) (hf : f ≤ g) : Piece R b g B :=
  ⟨h.room.trans hf,h.inside,h.connected,h.chart,widen_levels h.levels hb hf,
    h.gap,h.gap_cost.mono hb hf,h.gap_eq⟩

theorem thin (ho : ¬ IsOpen B) : ∃ k < n, Nonempty (CellChart B k) := by
  obtain ⟨k,⟨c⟩⟩ := h.chart
  refine ⟨k,lt_of_le_of_ne c.dimension ?_,⟨c⟩⟩
  intro he
  subst k
  exact ho (c.open_of_surjective (Finite.surjective_of_injective c.index.injective))

theorem open_of_contains {T : Set (RealSpace n)} (ht : T ⊆ B) (ho : IsOpen T) (hne : T.Nonempty) :
    IsOpen B := by
  obtain ⟨k,⟨c⟩⟩ := h.chart
  rcases c.open_or_thin with hh | hh
  · exact hh
  obtain ⟨x,hx,hx'⟩ := hh.inter_open_nonempty _ ho hne
  exact (hx' (subset_closure (ht hx))).elim

end Piece

/-- The vertical projection also has a compact presentation.
This property is inherited during the smaller-base induction. -/
def BasePiece (R : Blocks) (b f : ℕ) : {n : ℕ} → Set (RealSpace n) → Prop
  | 0, _ => True
  | _+1, S => Piece R b f (Fin.init '' S)

theorem BasePiece.mono (h : BasePiece R b f B) (hb : 2 ≤ b) (hf : f ≤ g) :
    BasePiece R b g B := by
  cases n with
  | zero => trivial
  | succ n => exact Piece.mono h hb hf

structure Cover (R : Blocks) (b f : ℕ) (X : Finset (Compact n)) (S : Set (RealSpace n)) where
  m : ℕ
  count : m ≤ b^f
  part : Fin m → Set (RealSpace n)
  piece : ∀ i, Piece R b f (part i)
  base : ∀ i, BasePiece R b f (part i)
  covers : ∀ x ∈ S, ∃ i, x ∈ part i
  compatible : ∀ i K, K ∈ X → part i ⊆ (K : Set (RealSpace n)) ∨ Disjoint (part i) (K : Set (RealSpace n))

def Cover.mono {X : Finset (Compact n)} {S : Set (RealSpace n)} (h : Cover R b f X S)
    (hb : 2 ≤ b) (hf : f ≤ g) : Cover R b g X S :=
  ⟨h.m,h.count.trans (power_le hb hf),h.part,fun i => (h.piece i).mono hb hf,
    fun i => (h.base i).mono hb hf,h.covers,h.compatible⟩

/-- Use the same budget iteration at all smaller arities. -/
def Ready (R : Blocks) (H : ℕ → ℕ) (b n d : ℕ) :=
  ∀ k ≤ n, ∀ f, k+2 ≤ f → ∀ X : Finset (Compact k), X.card ≤ b^f →
    (∀ K ∈ X, Fits R b f K) → Nonempty (Cover R b (iter H f d) X (openBox k))

end

end SharpLN.Presentation.CompactInduction
