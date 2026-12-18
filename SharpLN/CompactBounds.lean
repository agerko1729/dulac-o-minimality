module

public import SharpLN.CompactBudgets
public import SharpLN.OpenWalls
public import SharpLN.CompactPullbacks
import all SharpLN.CompressCylinders

@[expose] public section

/-!
# Common budgets for compact construction steps (§8)

Keep two extra units of format for graph cylinders
and comparisons. Each operation uses a fixed number
of steps in the primitive recursive budget iteration.
-/

namespace SharpLN.Presentation.CompactInduction

open LN Filtration Set Arity

set_option autoImplicit false

noncomputable section

variable {H E U V : ℕ → ℕ} {f g b n k : ℕ} {R : Blocks}

structure Estimates (R : Blocks) (H E U V : ℕ → ℕ) : Prop extends Majorant H E where
  source : SourceEstimate R E
  walls : PrimitiveWalls R U V
  wallF : ∀ f, U f ≤ H f
  wallD : ∀ f, V f ≤ H f

structure Fits (R : Blocks) (b f : ℕ) (K : Compact n) : Prop where
  room : n+2 ≤ f
  budget : K ∈ family (sources R) n f (b^f)

theorem Fits.mono {K : Compact n} (h : Fits R b f K) (hb : 2 ≤ b) (hg : f ≤ g) : Fits R b g K :=
  ⟨h.room.trans hg,family_mono hg (power_le hb hg) h.budget⟩

theorem Fits.project {K : Compact n} (h : Fits R b f K) (e : Fin k ↪ Fin n) :
    Fits R b f (projectSet e K) := by
  have hn : k ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  exact ⟨(Nat.add_le_add_right hn 2).trans h.room,family_projection h.budget e⟩

theorem Fits.join {K L : Compact n} (hK : Fits R b f K) (hL : Fits R b f L)
    (H : ℕ → ℕ) (hb : 2 ≤ b) : Fits R b (grow H f) (K ⊔ L) := by
  have hd := expand_linear H hb f
  exact ⟨hK.room.trans (grow_le H f),family_mono (grow_le H f) (by omega)
    (family_sup hK.budget hL.budget)⟩

namespace Estimates

variable (h : Estimates R H E U V) (hb : 2 ≤ b)

include h hb

theorem inter {K L : Compact n} (hs : Fits R b f K) (ht : Fits R b f L) :
    Fits R b (grow H f) (K ⊓ L) := by
  have hn := hs.room
  have hf := grow_large H f
  exact ⟨by omega,family_mono (by omega) (h.toMajorant.inter hb le_rfl le_rfl)
    (h.source.inter (by omega) hs.budget ht.budget)⟩

theorem cylinder {K : Compact n} (hs : Fits R b f K) : Fits R b (grow H f) (product K (cube 1)) := by
  have hn := hs.room
  have hf := grow_large H f
  exact ⟨by omega,family_mono (by omega) (h.toMajorant.cylinder hb f)
    (product_interval hs.budget (by omega)).1⟩

theorem restrict {K : Compact (n+1)} {L : Compact n} (hs : Fits R b f K) (ht : Fits R b f L) :
    Fits R b (iter H f 2) (restrictCompact K L) :=
  h.inter hb (hs.mono hb (grow_le H f)) (h.cylinder hb ht)

theorem extrude {K : Compact (n+1)} (hs : Fits R b f K) (above : Bool) (a : ℝ) :
    Fits R b (iter H f 2) (Presentation.extrude K above a) := by
  have hn := hs.room
  have hf := grow_large H f
  have hl : grow H f ≤ iter H f 2 := grow_le H (grow H f)
  exact ⟨by omega,family_mono (by omega) (h.toMajorant.extrusion hb f)
    (h.source.extrude_cost (by omega) hs.budget above a)⟩

theorem pull {K : Compact n} {L : Compact k} (hs : Fits R b f K) (ht : Fits R b f L)
    (e : Fin k ↪ Fin n) : Fits R b (iter H f 2) (compactPull K e L) := by
  have hn := hs.room
  have hf := grow_large H f
  have hl : grow H f ≤ iter H f 2 := grow_le H (grow H f)
  exact ⟨by omega,family_mono (by omega) (h.toMajorant.pullback hb f)
    (h.source.compactPull_cost hs.budget ht.budget e)⟩

theorem open_estimate {K : Compact (n+1)} (hs : Fits R b f K) :
    ∃ Z : Compact n, Fits R b (iter H f 6) Z ∧ MeasureTheory.volume (Z : Set (RealSpace n)) = 0 ∧
      ∀ B g, iter H f 6 ≤ g → Exhausted R B g (b^g) → IsConnected B →
        Disjoint B (Z : Set (RealSpace n)) → Nonempty (WallList R K B (iter H g 2) (b^iter H g 2)) := by
  let a := grow H f
  have hn := hs.room
  have hfa : f ≤ a := grow_le H f
  have hU : U f ≤ a := (h.wallF f).trans ((h.mono (Nat.le_succ f)).trans (grow_query H f))
  have hV : (b^f+2)^V f ≤ b^a := h.toMajorant.power hb (by omega) (h.wallD f)
  obtain ⟨Z,hz,hzn,hw⟩ := h.source.open_walls hs.budget (show n+1+1 ≤ a by omega)
    (c := b^a) (by
      intro L hL
      obtain ⟨W,Z,hp,ht⟩ := h.walls _ _ _ _ hL
      exact ⟨W,Z,⟨hp.covers,hp.boundW,hp.boundZ,family_mono hU hV hp.costW,
        family_mono hU hV hp.costZ,hp.nullW,hp.nullZ⟩,ht⟩)
  have he : iter H f 6 = iter H a 5 := rfl
  have ha : a ≤ iter H f 6 := he.symm ▸ iter_le H a 5
  have hf : collisionFormat a ≤ iter H f 6 := by
    have := grow_large H a
    have ht : grow H a ≤ iter H a 5 := iter_mono H a (show 1 ≤ 5 by omega)
    unfold collisionFormat
    omega
  have hv : b^a+collisionDegree E a (b^a) ≤ b^iter H f 6 := by rw [he]; exact h.toMajorant.collisions hb a
  refine ⟨Z,⟨by omega,family_mono hf hv hz⟩,hzn,?_⟩
  intro B g hg hx hc hd
  have hag := ha.trans hg
  obtain ⟨w⟩ := hw B g (b^g) hag (power_le hb hag) hx hc hd
  have hu : restrictFormat g ≤ iter H g 2 := by
    have := grow_large H g
    have hl : grow H g ≤ iter H g 2 := grow_le H (grow H g)
    unfold restrictFormat
    omega
  have he := h.toMajorant.restrict hb g
  exact ⟨⟨w.k,w.size.trans he,w.val,w.graph,fun i => family_mono hu he (w.budget i),
    w.image,w.continuous,w.inside,w.covers⟩⟩

end Estimates

end

end SharpLN.Presentation.CompactInduction
