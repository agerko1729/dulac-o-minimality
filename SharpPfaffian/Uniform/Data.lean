module

public import SharpPfaffian.Uniform.Scale
public import SharpLN.FirstCover

@[expose] public section

/-!
# Changing the base of a compact cost

The underlying sets and charts are those of the compact induction.
The map on covers also preserves the indexing and the individual
parts by definition.
-/

namespace SharpLN.Uniform

open LN Filtration Set Presentation Presentation.Arity

set_option autoImplicit false

noncomputable section

variable {n : ℕ}

abbrev Fits (R : Blocks) (H : ℕ → ℕ) (b f : ℕ) (K : Compact n) :=
  CompactInduction.Fits R (radix H b f) f K

abbrev Piece (R : Blocks) (H : ℕ → ℕ) (b f : ℕ) (B : Set (RealSpace n)) :=
  CompactInduction.Piece R (radix H b f) f B

abbrev BasePiece (R : Blocks) (H : ℕ → ℕ) (b f : ℕ) (B : Set (RealSpace n)) :=
  CompactInduction.BasePiece R (radix H b f) f B

abbrev Cover (R : Blocks) (H : ℕ → ℕ) (b f : ℕ)
    (X : Finset (Compact n)) (S : Set (RealSpace n)) :=
  CompactInduction.Cover R (radix H b f) f X S

abbrev ArrayCover (R : Blocks) (H : ℕ → ℕ) (b f : ℕ) (X : Finset (Compact (n+1))) :=
  CompactInduction.ArrayCover R (radix H b f) f X

abbrev WallArray (R : Blocks) (H : ℕ → ℕ) (b f : ℕ)
    (X : Finset (Compact (n+1))) (B : Set (RealSpace n)) :=
  CompactInduction.WallArray R X B (radix H b f) f

variable {R : Blocks} {H U : ℕ → ℕ} {b c f g d e : ℕ}
variable {B : Set (RealSpace n)} {X : Finset (Compact n)}

theorem move_levels (p : Exhausted R B f d) (hf : f ≤ g) (hd : d ≤ e) :
    Exhausted R B g e := by
  obtain ⟨q,hm,hq,he⟩ := p
  exact ⟨q,hm,fun i => family_mono hf hd (hq i),he⟩

theorem move_fit {K : Compact n} (h : CompactInduction.Fits R b f K)
    (hf : f ≤ g) (hd : b^f ≤ c^g) : CompactInduction.Fits R c g K :=
  ⟨h.room.trans hf,family_mono hf hd h.budget⟩

theorem move_piece (p : CompactInduction.Piece R b f B) (hf : f ≤ g) (hd : b^f ≤ c^g) :
    CompactInduction.Piece R c g B :=
  ⟨p.room.trans hf,p.inside,p.connected,p.chart,move_levels p.levels hf hd,
    p.gap,move_fit p.gap_cost hf hd,p.gap_eq⟩

theorem move_base (p : CompactInduction.BasePiece R b f B) (hf : f ≤ g) (hd : b^f ≤ c^g) :
    CompactInduction.BasePiece R c g B := by
  cases n with
  | zero => trivial
  | succ n => exact move_piece p hf hd

def move_cover (p : CompactInduction.Cover R b f X B) (hf : f ≤ g) (hd : b^f ≤ c^g) :
    CompactInduction.Cover R c g X B :=
  ⟨p.m,p.count.trans hd,p.part,fun i => move_piece (p.piece i) hf hd,
    fun i => move_base (p.base i) hf hd,p.covers,p.compatible⟩

def move_array {Y : Finset (Compact (n+1))} (p : CompactInduction.WallArray R Y B b f)
    (hd : b^f ≤ c^f) : CompactInduction.WallArray R Y B c f :=
  ⟨p.m,p.count.trans hd,p.height,p.support,p.continuous,p.graph,p.bounds,
    fun i => move_fit (p.fits i) le_rfl hd,p.bottom,p.top,p.edges⟩

theorem fits_mono {K : Compact n} (p : Fits R H b f K) (hh : Monotone H)
    (hb : 2 ≤ b) (hf : f ≤ g) : Fits R H b g K :=
  move_fit p hf (size_mono hh hb hf)

theorem piece_mono (p : Piece R H b f B) (hh : Monotone H)
    (hb : 2 ≤ b) (hf : f ≤ g) : Piece R H b g B :=
  move_piece p hf (size_mono hh hb hf)

def cover_mono (p : Cover R H b f X B) (hh : Monotone H)
    (hb : 2 ≤ b) (hf : f ≤ g) : Cover R H b g X B :=
  move_cover p hf (size_mono hh hb hf)

def Ready (R : Blocks) (U H : ℕ → ℕ) (b n d : ℕ) : Prop :=
  ∀ k ≤ n, ∀ f, k+2 ≤ f → ∀ X : Finset (Compact k), X.card ≤ size H b f →
    (∀ K ∈ X, Fits R H b f K) → Nonempty (Cover R H b (iter U f d) X (openBox k))

theorem Ready.array {k : ℕ} {ι : Type*} [Fintype ι] (h : Ready R U H b n d) (hk : k ≤ n)
    (T : ι → Compact k) (hroom : k+2 ≤ f) (hc : Fintype.card ι ≤ size H b f)
    (ht : ∀ i, Fits R H b f (T i)) :
    Nonempty (Cover R H b (iter U f d) (CompactInduction.testFamily T) (openBox k)) := by
  classical
  apply h k hk f hroom (CompactInduction.testFamily T)
  · exact Finset.card_image_le.trans hc
  · intro L hL
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hL
    exact ht j

end

end SharpLN.Uniform
