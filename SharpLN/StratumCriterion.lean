module

public import SharpLN.ProjectionStrata
public import SharpLN.PrimitiveCriterion

@[expose] public section

/-!
# Effective sharp o-minimality from strata of graph products (§§6–9)

The local alternative and the component estimate involve
only graph products on compact polynomial sign supports.
Neither refers to components of definable projections,
limits, definability, nor decomposition in its hypotheses.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

variable {H E U V : ℕ → ℕ} {R : Blocks}

namespace CompactInduction

open Arity

variable {b f g d e : ℕ}

private theorem plus_bound (H : ℕ → ℕ) (hb : 2 ≤ b) (hd : d ≤ b^f) (he : e ≤ b^f) :
    d+e+2 ≤ b^grow H f := by
  have := expand_linear H hb f
  omega

private theorem times_bound (H : ℕ → ℕ) (hb : 2 ≤ b) (hd : d ≤ b^f) (he : e ≤ b^f) :
    d*e+1 ≤ b^grow H f := by
  have := expand_product H hb f
  have := Nat.mul_le_mul hd he
  omega

theorem Majorant.patch (h : Majorant H E) (hb : 2 ≤ b) (hf : f ≤ g) (hd : d ≤ b^g) :
    patchDegree E f d ≤ b^iter H g 6 := by
  let k := iter H g
  have hm {i j : ℕ} (hij : i ≤ j) : b^(k i) ≤ b^(k j) := power_le hb (iter_mono H g hij)
  have he (i : ℕ) : E f+2 ≤ H (k i) := by
    have ha := (h.bounds f).trans (h.mono (hf.trans (iter_le H g i)))
    change 128+E f+interExponent E f ≤ H (k i) at ha
    omega
  have h₁ : d+d+2 ≤ b^(k 1) := plus_bound H hb hd hd
  have h₂ : (d+d+2)^E f ≤ b^(k 2) :=
    h.power hb (h₁.trans (Nat.le_add_right _ _)) ((Nat.le_add_right _ _).trans (he 1))
  let D := fullDegree E f (d+d)
  have h₃ : D ≤ b^(k 3) := times_bound H hb h₂
    ((Nat.le_succ _).trans (h₁.trans (hm (by decide : 1 ≤ 2))))
  have h₄ : D+d+2 ≤ b^(k 4) := plus_bound H hb h₃ (hd.trans (hm (by decide : 0 ≤ 3)))
  have h₅ : (D+d+2)^(E f+2) ≤ b^(k 5) :=
    h.power hb (h₄.trans (Nat.le_add_right _ _)) (he 4)
  exact (Nat.le_add_right _ _).trans (plus_bound H hb (h₃.trans (hm (by decide : 3 ≤ 5))) h₅)

def wallTotal (H : ℕ → ℕ) (F : ℕ) := iter H (F+1) 10

theorem wallTotal_primrec (hp : Primrec H) : Primrec (wallTotal H) :=
  (iter_primrec hp).comp Primrec.succ (.const _)

theorem wallTotal_mono (hm : Monotone H) : Monotone (wallTotal H) :=
  fun _ _ hh => iter_format hm _ (Nat.succ_le_succ hh)

theorem major_walls (h : Majorant (major E U V) E) (F D : ℕ) :
    F+U F ≤ wallTotal (major E U V) F ∧
    D*termWallsDegree E U V F D+1 ≤ (D+2)^wallTotal (major E U V) F := by
  let H := major E U V
  let b := D+2
  let k := iter H (F+1)
  let d := stratumDegree V F D
  have hb : 2 ≤ b := by unfold b; omega
  have hm {i j : ℕ} (hij : i ≤ j) : b^(k i) ≤ b^(k j) := power_le hb (iter_mono H (F+1) hij)
  have hl (i : ℕ) : F+1 ≤ k i := iter_le H _ _
  have hq : H F ≤ k 1 := (h.mono (show F ≤ F+1+1 by omega)).trans (grow_query H (F+1))
  have hu : U F ≤ k 1 := (show U F ≤ H F by unfold H major; omega).trans hq
  have hF : F+U F ≤ k 2 := by
    have ha : 1024*(k 1+8) ≤ k 2 := grow_large H _
    have := hl 1
    omega
  have hD : D ≤ b^(k 0) := by
    have := power_le hb (show 1 ≤ k 0 by have := hl 0; omega)
    rw [pow_one] at this
    exact (Nat.le_add_right _ _).trans this
  have h₁ : D+(2*F+2)+2 ≤ b^(k 1) := by
    have ha : 1024*(b^(k 0)+(F+1)+1) ≤ b^(k 1) := expand_linear H hb (F+1)
    omega
  have he : V F ≤ H (k 1) := (show V F ≤ H F by unfold H major; omega).trans
    (h.mono (by have := hl 1; omega))
  have h₂ : d ≤ b^(k 2) := h.power hb (h₁.trans (Nat.le_add_right _ _)) he
  have h₃ : patchDegree E (U F) d ≤ b^(k 8) := by
    have hp := h.patch hb (show U F ≤ k 2 by omega) h₂
    rw [show k 8 = iter H (k 2) 6 from iter_append H (F+1) 2 6]
    exact hp
  have h₄ : termWallsDegree E U V F D ≤ b^(k 9) :=
    times_bound H (f := k 8) hb (h₂.trans (hm (by decide : 2 ≤ 8))) h₃
  exact ⟨hF.trans (iter_mono H (F+1) (by decide : 2 ≤ 10)),
    times_bound H (f := k 9) hb (hD.trans (hm (by decide : 0 ≤ 9))) h₄⟩

end CompactInduction

open CompactInduction

theorem walls_of_projection_strata (src : SourceEstimate R E) (localBound : ProjectionStrata R U V)
    (he : Monotone E) (hu : Monotone U) (hv : Monotone V) :
    PrimitiveWalls R (wallTotal (major E U V)) (wallTotal (major E U V)) := by
  intro n F D K hK
  obtain ⟨W⟩ := localBound.primitive src hK
  obtain ⟨hf,hd⟩ := major_walls (common_majorant he hu hv) F D
  let X := W.mono subset_rfl hf hd
  exact ⟨X.W,X.Z,⟨X.covers,X.boundW,X.boundZ,X.costW,X.costZ,X.nullW,X.nullZ⟩,X.persist⟩

theorem effective_of_projection_strata (src : SourceEstimate MarginBlocks E)
    (localBound : ProjectionStrata MarginBlocks U V) (pe : Primrec E) (pu : Primrec U)
    (pv : Primrec V) (he : Monotone E) (hu : Monotone U) (hv : Monotone V) : EffectiveLNExp := by
  have hp := wallTotal_primrec (major_primrec pe pu pv)
  have hm := wallTotal_mono (major_mono he hu hv)
  exact effective_of_primitive_walls src (walls_of_projection_strata src localBound he hu hv)
    pe hp hp he hm hm

end SharpLN.Presentation
