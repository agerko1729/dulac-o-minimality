module

public import SharpPfaffian.Geometry.Model

@[expose] public section

/-!
# Projected rank data on a triangular patch

The labels of the last prefix already give all the ranks
needed in the wall construction of `SharpLN.RankStrata`.
-/

namespace SharpLN.Triangular.Patch

open LN Presentation Set Module

set_option autoImplicit false

noncomputable section

variable {m n j F D : ℕ} {W : Set (RealSpace m)} {P : Model W} (T : Patch P)

def sample : RealSpace m := by
  classical
  exact if ha : T.source.Nonempty then ha.choose else 0

theorem at_sample (hj : j ≤ m) {x : RealSpace m} (hx : x ∈ T.source) :
    CoordinateRanks.label (P.plane T.plane j x) = CoordinateRanks.label (P.plane T.plane j T.sample) := by
  classical
  have h : T.source.Nonempty := ⟨x,hx⟩
  exact T.labels j hj x hx _ (by simpa only [sample,dite_eq_left h] using h.choose_spec)

def dimension (j : ℕ) := finrank ℝ (P.plane T.plane j T.sample)

def rank (j : ℕ) (e : Fin n ↪ Fin m) :=
  finrank ℝ ((P.plane T.plane j T.sample).map (linearProject e).toLinearMap)

theorem dim_eq (hj : j ≤ m) {x : RealSpace m} (hx : x ∈ T.carrier j) :
    finrank ℝ (P.plane T.plane j x) = T.dimension j := CoordinateRanks.dimension (T.at_sample hj hx.1)

theorem rank_eq (hj : j ≤ m) (e : Fin n ↪ Fin m) {x : RealSpace m} (hx : x ∈ T.carrier j) :
    finrank ℝ ((P.plane T.plane j x).map (linearProject e).toLinearMap) = T.rank j e :=
  CoordinateRanks.image (T.at_sample hj hx.1) e

theorem rank_stratum (hj : j ≤ m) {R : Blocks} (e : Fin (n+1) ↪ Fin m)
    {K : Compact m} {f : RealSpace m → ℝ} (hs : sources R m (K : Set (RealSpace m)) F D)
    (hf : LevelCosts f D) (he : patch K f = T.carrier j) :
    ∃ Q : RankStratum R e F D, Q.carrier = T.carrier j := by
  let Q : RankStratum R e F D := {
    K := K
    f := f
    source := hs
    levels := hf
    plane := P.plane T.plane j
    dim := T.dimension j
    target := T.rank j e
    base := T.rank j (baseIndex e)
    charts := by rw [he]; exact fun _ hx => T.sheets hj hx
    dim_eq _ hx := T.dim_eq hj (he ▸ hx)
    target_eq _ hx := T.rank_eq hj e (he ▸ hx)
    base_eq _ hx := T.rank_eq hj (baseIndex e) (he ▸ hx)
    labels x hx i hv y hy := CoordinateRanks.vanish (T.labels j hj x (he ▸ hx).1 y (he ▸ hy).1) e i hv }
  exact ⟨Q,he⟩

end
end SharpLN.Triangular.Patch
