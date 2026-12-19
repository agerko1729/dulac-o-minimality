module

public import SharpLN.ContactModels
public import SharpLN.CleanIntersection

@[expose] public section

/-!
# Sheets on semialgebraic patches and their graph intersections
-/

namespace SharpLN.Presentation

open LN SmoothSA Set Module Function Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {m D d : ℕ} {x : RealSpace m}

theorem patch_sheet (T : SmoothSA.Patch m D) (hx : x ∈ T.source) :
    Nonempty (LocalSheet T.source T.plane m x) := by
  let f := equations T.polys
  have hf : ContDiff ℝ 1 f := (smooth_equations T.polys).of_le (by simp)
  let P := fderiv ℝ f
  have he : (P x).range = ⊤ := LinearMap.range_eq_top.mpr (T.rank x hx)
  let M : RankSlice.Model f x := {
    T := P
    M := 0
    pos := le_rfl
    continuous := hf.contDiffAt.continuousAt_fderiv one_ne_zero
    eq := rfl
    error := Eventually.of_forall (fun _ => by simp [P])
    rank := Eventually.of_forall (fun y => Submodule.finrank_mono (show (P y).range ≤ (P x).range by rw [he]; exact le_top)) }
  obtain ⟨c⟩ := M.fiber hf.contDiffAt (T.zero x hx)
  have ht : Tendsto c.u (𝓝 c.z) (𝓝 x) := by simpa only [c.eq] using c.germ.2.1.continuousAt.tendsto
  refine ⟨⟨c.u,c.z,c.eq,fun V hV => (nhdsWithin_mono x (show T.source ⊆ {y | f y = 0} from T.zero))
    (c.back V hV),?_⟩⟩
  filter_upwards [c.model,ht.eventually (T.local_eq x hx)] with y hy he
  exact ⟨he hy.1,hy.2⟩

namespace ContactModel

variable {W H : Set (RealSpace m)} (P : ContactModel W H d) (T : SmoothSA.Patch m D)

def tangent (z : RealSpace m) := T.plane z ⊓ (P.field z).ker

theorem sheet (hT : T.source ⊆ W) (hx : x ∈ T.source ∩ H)
    (hr : ∀ y ∈ T.source, finrank ℝ ((T.plane y).map (P.field y).toLinearMap) ≤
      finrank ℝ ((T.plane x).map (P.field x).toLinearMap)) :
    Nonempty (LocalSheet (T.source ∩ H) (P.tangent T) m x) := by
  obtain ⟨c⟩ := patch_sheet T hx.1
  obtain ⟨M,hM,hm⟩ := P.error (hT hx.1) hx.2
  exact c.clean hx.2 (P.smooth (hT hx.1)) (P.continuousAt (hT hx.1))
    (Eventually.of_forall fun y hy => P.exact y (hT hy)) hM hm hr

end ContactModel

end

end SharpLN.Presentation
