module

public import SharpLN.ContactLabels
public import SharpLN.AmbientSheets

@[expose] public section

/-!
# Constant ranks on the graph intersections of colored patches
-/

namespace SharpLN.Presentation.ContactModel

open LN SmoothSA Set Module

set_option autoImplicit false

noncomputable section

variable {m n d D F c : ℕ} {R : Blocks} {W H : Set (RealSpace m)}
  (P : ContactModel W H d) (T : SmoothSA.Patch m D)

theorem rank_eq (h : T.constant P.color) {x y : RealSpace m} (hx : x ∈ T.source) (hy : y ∈ T.source) :
    finrank ℝ ((T.plane x).map (P.field x).toLinearMap) =
      finrank ℝ ((T.plane y).map (P.field y).toLinearMap) := by
  have hd := CoordinateRanks.dimension (h x hx y hy)
  have ha := rank_inf_kernel (T.plane x) (P.field x).toLinearMap
  have hb := rank_inf_kernel (T.plane y) (P.field y).toLinearMap
  have hc := Nat.add_left_cancel ((T.dim hx).trans (T.dim hy).symm)
  rw [hd,hc] at ha
  exact Nat.add_right_cancel (ha.trans hb.symm)

/-- Given a compact support with a single strict level
cut for the patch, all analytic fields of the rank
stratum follow from its color. -/
theorem rank_stratum (e : Fin (n+1) ↪ Fin m) (hT : T.source ⊆ W) (h : T.constant P.color)
    {K : Compact m} {f : RealSpace m → ℝ}
    (hs : sources R m (K : Set (RealSpace m)) F c) (hf : LevelCosts f c)
    (he : patch K f = T.source ∩ H) :
    ∃ Q : RankStratum R e F c, Q.carrier = T.source ∩ H := by
  classical
  let a : RealSpace m := if ha : T.source.Nonempty then ha.choose else 0
  have ha (x) (hx : x ∈ T.source) : a ∈ T.source := by
    have hh : T.source.Nonempty := ⟨x,hx⟩
    simpa only [a,dite_eq_left hh] using hh.choose_spec
  let L := P.tangent T
  have hC {x y : RealSpace m} (hx : x ∈ T.source) (hy : y ∈ T.source) :
      CoordinateRanks.label (L x) = CoordinateRanks.label (L y) := h x hx y hy
  have hA {x : RealSpace m} (hx : x ∈ patch K f) :
      CoordinateRanks.label (L x) = CoordinateRanks.label (L a) :=
    hC (he ▸ hx).1 (ha x (he ▸ hx).1)
  let Q : RankStratum R e F c := {
    K := K
    f := f
    source := hs
    levels := hf
    plane := L
    dim := finrank ℝ (L a)
    target := finrank ℝ ((L a).map (linearProject e).toLinearMap)
    base := finrank ℝ ((L a).map (linearProject (baseIndex e)).toLinearMap)
    charts := by
      rw [he]
      exact fun x hx => ⟨m,P.sheet T hT hx (fun y hy => (P.rank_eq T h hy hx.1).le)⟩
    dim_eq _ hx := CoordinateRanks.dimension (hA hx)
    target_eq _ hx := CoordinateRanks.image (hA hx) e
    base_eq _ hx := CoordinateRanks.image (hA hx) (baseIndex e)
    labels _ hx i hv _ hy := CoordinateRanks.vanish ((hA hx).trans (hA hy).symm) e i hv }
  exact ⟨Q,he⟩

end

end SharpLN.Presentation.ContactModel
