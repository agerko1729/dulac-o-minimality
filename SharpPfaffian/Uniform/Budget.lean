module

public import SharpPfaffian.Uniform.Scale
public import SharpLN.CompactBounds

@[expose] public section

/-!
# Individual steps in the compact induction
-/

namespace SharpLN.Uniform

open LN Filtration Set Presentation Presentation.Arity

set_option autoImplicit false

noncomputable section

variable {U H : ℕ → ℕ} {R : Blocks} {b f g d e : ℕ}

structure Estimates (R : Blocks) (U H : ℕ → ℕ) : Prop where
  monoU : Monotone U
  monoH : Monotone H
  source : SourceEstimate R H
  walls : PrimitiveWalls R U H

namespace Estimates

variable (h : Estimates R U H) (hb : 2 ≤ b)

include h hb

theorem power (hd : d ≤ size H b f + 7) (he : e ≤ H f) :
    d ^ e ≤ size H b (grow U f) := by
  have hh := (degree_major h.monoH).bounds f
  exact ((degree_major h.monoH).power (radix_large hb H f) hd (by omega)).trans
    (absorb h.monoH hb U f)

theorem inter_cost (hf : f ≤ g) (hd : d ≤ size H b g) :
    interDegree H f d ≤ size H b (grow U g) :=
  ((degree_major h.monoH).inter (radix_large hb H g) hf hd).trans (absorb h.monoH hb U g)

theorem level_cost (hf : f ≤ g) (hd : d ≤ size H b g) (he : e ≤ 3) :
    levelDegree H f d e ≤ size H b (grow U g) :=
  ((degree_major h.monoH).level (radix_large hb H g) hf hd he).trans (absorb h.monoH hb U g)

theorem cylinder_cost (f : ℕ) : cylinderDegree (size H b f) ≤ size H b (grow U f) :=
  ((degree_major h.monoH).cylinder (radix_large hb H f) f).trans (absorb h.monoH hb U f)

theorem pair_cost (f : ℕ) :
    productDegree (size H b f) (size H b f+size H b f) ≤ size H b (grow U f) :=
  ((degree_major h.monoH).pair (radix_large hb H f) f).trans (absorb h.monoH hb U f)

theorem restrict_cost (f : ℕ) : restrictDegree H f (size H b f) ≤ size H b (iter U f 2) := by
  have hg := grow_large U f
  exact h.inter_cost hb (show f+f ≤ grow U f by omega) (h.cylinder_cost hb f)

theorem extrusion_cost (f : ℕ) : extrudeDegree H f (size H b f) ≤ size H b (iter U f 2) := by
  have hg := grow_large U f
  exact h.level_cost hb (show f+f ≤ grow U f by omega) (h.cylinder_cost hb f) (by omega)

theorem pullback_cost (f : ℕ) :
    levelDegree H (f+f) (productDegree (size H b f) (size H b f+size H b f)) 3 ≤
      size H b (iter U f 2) := by
  have hg := grow_large U f
  exact h.level_cost hb (show f+f ≤ grow U f by omega) (h.pair_cost hb f) le_rfl

theorem collision_cost (f : ℕ) :
    size H b f + collisionDegree H f (size H b f) ≤ size H b (iter U f 5) := by
  have hg := grow_large U f
  have hF : collisionFormat f ≤ iter U f 2 :=
    le_trans (show collisionFormat f ≤ grow U f by unfold collisionFormat; omega) (grow_le _ _)
  have h₁ := h.level_cost hb hF (h.restrict_cost hb f) (show 2 ≤ 3 by omega)
  have h₂ : collisionDegree H f (size H b f) ≤ size H b (iter U f 4) :=
    h.level_cost hb (hF.trans (grow_le U _)) h₁ (by omega)
  have h₃ := size_mono h.monoH hb (iter_le U f 4)
  have h₄ := linear h.monoH hb U (iter U f 4)
  rw [show iter U f 5 = grow U (iter U f 4) from rfl]
  omega

end Estimates

end

end SharpLN.Uniform
