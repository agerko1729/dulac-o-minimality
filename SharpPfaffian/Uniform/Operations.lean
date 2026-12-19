module

public import SharpPfaffian.Uniform.Budget
public import SharpPfaffian.Uniform.Data
import all SharpLN.CompressCylinders

@[expose] public section

/-!
# Compact operations at a format independent of the source rate

The geometry is the `SourceEstimate` and `PrimitiveWalls`
construction. Compact intersections and restrictions use the
degree inequalities from `Uniform.Budget`.
-/

namespace SharpLN.Uniform

open LN Filtration Set Presentation Presentation.Arity

set_option autoImplicit false

noncomputable section

variable {U H : ℕ → ℕ} {f g b n k : ℕ} {R : Blocks}

theorem increase_levels {B : Set (RealSpace n)} (hh : Monotone H)
    (p : Exhausted R B f (size H b f)) (hb : 2 ≤ b) (hf : f ≤ g) :
    Exhausted R B g (size H b g) :=
  move_levels p hf (size_mono hh hb hf)

theorem join_fit {K L : Compact n} (p : Fits R H b f K) (q : Fits R H b f L)
    (hh : Monotone H) (U : ℕ → ℕ) (hb : 2 ≤ b) : Fits R H b (grow U f) (K ⊔ L) :=
  move_fit (p.join q U (radix_large hb H f)) le_rfl
    (Nat.pow_le_pow_left (radix_mono hh hb (grow_le U f)) _)

namespace Estimates

variable (h : Estimates R U H) (hb : 2 ≤ b)

include h hb

theorem inter {K L : Compact n} (hs : Fits R H b f K) (ht : Fits R H b f L) :
    Fits R H b (grow U f) (K ⊓ L) := by
  have hn := hs.room
  have hf := grow_large U f
  exact ⟨by omega,family_mono (by omega) (h.inter_cost hb le_rfl le_rfl)
    (h.source.inter (by omega) hs.budget ht.budget)⟩

theorem cylinder {K : Compact n} (hs : Fits R H b f K) : Fits R H b (grow U f) (product K (cube 1)) := by
  have hn := hs.room
  have hf := grow_large U f
  exact ⟨by omega,family_mono (by omega) (h.cylinder_cost hb f)
    (product_interval hs.budget (by omega)).1⟩

theorem restrict {K : Compact (n+1)} {L : Compact n} (hs : Fits R H b f K) (ht : Fits R H b f L) :
    Fits R H b (iter U f 2) (restrictCompact K L) :=
  h.inter hb (fits_mono hs h.monoH hb (grow_le U f)) (h.cylinder hb ht)

theorem extrude {K : Compact (n+1)} (hs : Fits R H b f K) (above : Bool) (a : ℝ) :
    Fits R H b (iter U f 2) (Presentation.extrude K above a) := by
  have hn := hs.room
  have hf := grow_large U f
  have hl : grow U f ≤ iter U f 2 := grow_le U (grow U f)
  exact ⟨by omega,family_mono (by omega) (h.extrusion_cost hb f)
    (h.source.extrude_cost (by omega) hs.budget above a)⟩

theorem pull {K : Compact n} {L : Compact k} (hs : Fits R H b f K) (ht : Fits R H b f L)
    (e : Fin k ↪ Fin n) : Fits R H b (iter U f 2) (compactPull K e L) := by
  have hn := hs.room
  have hf := grow_large U f
  have hl : grow U f ≤ iter U f 2 := grow_le U (grow U f)
  exact ⟨by omega,family_mono (by omega) (h.pullback_cost hb f)
    (h.source.compactPull_cost hs.budget ht.budget e)⟩

theorem open_estimate {K : Compact (n+1)} (hs : Fits R H b f K) :
    ∃ Z : Compact n, Fits R H b (iter U f 6) Z ∧ MeasureTheory.volume (Z : Set (RealSpace n)) = 0 ∧
      ∀ B g, iter U f 6 ≤ g → Exhausted R B g (size H b g) → IsConnected B →
        Disjoint B (Z : Set (RealSpace n)) → Nonempty (WallList R K B (iter U g 2) (size H b (iter U g 2))) := by
  let a := grow U f
  have hn := hs.room
  have hfa : f ≤ a := grow_le U f
  have hU : U f ≤ a := (h.monoU (Nat.le_succ f)).trans (grow_query U f)
  have hV : (size H b f+2)^H f ≤ size H b a := h.power hb (by omega) le_rfl
  obtain ⟨Z,hz,hzn,hw⟩ := h.source.open_walls hs.budget (show n+1+1 ≤ a by omega)
    (c := size H b a) (by
      intro L hL
      obtain ⟨W,Z,hp,ht⟩ := h.walls _ _ _ _ hL
      exact ⟨W,Z,⟨hp.covers,hp.boundW,hp.boundZ,family_mono hU hV hp.costW,
        family_mono hU hV hp.costZ,hp.nullW,hp.nullZ⟩,ht⟩)
  have he : iter U f 6 = iter U a 5 := rfl
  have ha : a ≤ iter U f 6 := he.symm ▸ iter_le U a 5
  have hf : collisionFormat a ≤ iter U f 6 := by
    have := grow_large U a
    have ht : grow U a ≤ iter U a 5 := iter_mono U a (show 1 ≤ 5 by omega)
    unfold collisionFormat
    omega
  have hv : size H b a+collisionDegree H a (size H b a) ≤ size H b (iter U f 6) := by rw [he]; exact h.collision_cost hb a
  refine ⟨Z,⟨by omega,family_mono hf hv hz⟩,hzn,?_⟩
  intro B g hg hx hc hd
  have hag := ha.trans hg
  obtain ⟨w⟩ := hw B g (size H b g) hag (size_mono h.monoH hb hag) hx hc hd
  have hu : restrictFormat g ≤ iter U g 2 := by
    have := grow_large U g
    have hl : grow U g ≤ iter U g 2 := grow_le U (grow U g)
    unfold restrictFormat
    omega
  have he := h.restrict_cost hb g
  exact ⟨⟨w.k,w.size.trans he,w.val,w.graph,fun i => family_mono hu he (w.budget i),
    w.image,w.continuous,w.inside,w.covers⟩⟩

end Estimates

end

end SharpLN.Uniform
