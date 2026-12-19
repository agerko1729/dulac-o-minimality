module

public import SharpPfaffian.Extension.Tables

@[expose] public section

/-!
# Effective sharpness from source and wall estimates

Separate the charged inputs from the compact table generators.
Neither projected wall envelopes nor limits have to be definable.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Presentation.CompactInduction

variable {L : Assignment} {R : Blocks} {E U V G : ℕ → ℕ}

theorem Charges.grow {U' V' : ℕ → ℕ} (ch : Charges L R U V)
    (hu : ∀ F, U F ≤ U' F) (hv : ∀ F, V F ≤ V' F) : Charges L R U' V' :=
  ⟨ch.arity, ch.zero, fun n X F D hx hd => table_mono (ch.atom n X F D hx hd)
    (hu F) (Nat.pow_le_pow_right (by omega) (hv F))⟩

theorem grow_covers {U' V' : ℕ → ℕ} (cov : CoverBounds (sources R) compress U V)
    (hu : ∀ F, U F ≤ U' F) (hv : ∀ F, V F ≤ V' F) :
    CoverBounds (sources R) compress U' V' := by
  intro n F D hn s hs hX
  obtain ⟨m, hm, ⟨P⟩⟩ := cov n F D hn s hs hX
  have hd : (D+2)^V F ≤ (D+2)^V' F := Nat.pow_le_pow_right (by omega) (hv F)
  exact ⟨m, hm.trans hd, ⟨⟨P.part, P.covers, P.preconnected, P.compatible,
    fun i => table_mono (P.bases i) (hu F) hd⟩⟩⟩

def wallRate (E U V G : ℕ → ℕ) (F : ℕ) := coverTotal (major E U V) F + G F

theorem wallRate_mono (he : Monotone E) (hu : Monotone U) (hv : Monotone V) (hg : Monotone G) :
    Monotone (wallRate E U V G) :=
  fun _ _ h => Nat.add_le_add (coverTotal_mono (major_mono he hu hv) h) (hg h)

theorem wallRate_primrec (pe : Primrec E) (pu : Primrec U) (pv : Primrec V) (pg : Primrec G) :
    Primrec (wallRate E U V G) :=
  Primrec.nat_add.comp (coverTotal_primrec (major_primrec pe pu pv)) pg

theorem sharp_of_walls (src : SourceEstimate R E) (walls : PrimitiveWalls R U V)
    (ch : Charges L R G G) (he : Monotone E) (hu : Monotone U) (hv : Monotone V)
    (hg : Monotone G) :
    Sharp L (Seed L R) (cellRate E (wallRate E U V G) (wallRate E U V G)) := by
  have hl (F) : coverTotal (major E U V) F ≤ wallRate E U V G F := Nat.le_add_right _ _
  have hr (F) : G F ≤ wallRate E U V G F := Nat.le_add_left _ _
  have hm := wallRate_mono he hu hv hg
  exact sharp_of_covers (ch.grow hr hr) src
    (grow_covers (covers_of_primitive_walls src walls he hu hv) hl hl) he hm hm

theorem effective_of_walls (src : SourceEstimate R E) (walls : PrimitiveWalls R U V)
    (ch : Charges L R G G) (pe : Primrec E) (pu : Primrec U) (pv : Primrec V) (pg : Primrec G)
    (he : Monotone E) (hu : Monotone U) (hv : Monotone V) (hg : Monotone G) :
    Effective L := by
  have hp := wallRate_primrec pe pu pv pg
  exact ⟨_, _, cellRate_primrec pe hp hp, sharp_of_walls src walls ch he hu hv hg⟩

theorem effective_of_strata (src : SourceEstimate R E) (hs : ProjectionStrata R U V)
    (ch : Charges L R G G) (pe : Primrec E) (pu : Primrec U) (pv : Primrec V) (pg : Primrec G)
    (he : Monotone E) (hu : Monotone U) (hv : Monotone V) (hg : Monotone G) :
    Effective L := by
  have hp := wallTotal_primrec (major_primrec pe pu pv)
  have hm := wallTotal_mono (major_mono he hu hv)
  exact effective_of_walls src (walls_of_projection_strata src hs he hu hv) ch
    pe hp hp pg he hm hm hg

end SharpLN.Extension
