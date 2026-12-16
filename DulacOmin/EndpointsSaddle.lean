module

public import DulacOmin.Endpoints
public import DulacOmin.EndpointsSplit

@[expose] public section

/-! # Positive-time passages at a saddle with arbitrary real ratio -/

noncomputable section
open Set Dulac Dulac.Surface Hilbert16.Interior Hilbert16.Interior.Bridge

namespace DulacOmin.Transport

variable {T : Set Atom} {rev : Bool} {V : Plane → ℝ} {a d : ℝ} {F : Args → ℝ}

theorem Transfers.definable (hf : Transfers rev V a d F) (hi : Inward V a d)
    (hV : AnalyticOnNhd ℝ V (region a d)) (ha : 0 < a) (hd : 0 < d)
    (hc : Code T (domain a d) F) (han : AnalyticOnNhd ℝ F (domain a d)) :
    Definable T (runSet (field rev V) (region a d)) := by
  let A : Chart T (domain a d) :=
    ((Chart.interval ha).prod (Chart.ray 0)).prod (Chart.symmInterval hd)
  have hx (t : ℝ) : Code T (domain a d) (fun u => xval rev u.1.1 u.1.2 t) :=
    Code.first.fst.mul (((Code.const 1).mul Code.first.snd).neg.mul (Code.const (side rev t))).exp
  have hy (t : ℝ) (u : Args) : AnalyticAt ℝ (fun w => xval rev w.1.1 w.1.2 t) u :=
    (analyticAt_fst.comp analyticAt_fst).mul
      (analytic_layer rev 1 (analyticAt_snd.comp analyticAt_fst) analyticAt_const)
  have hc' : Code T (domain a d) (pair rev F) := ((hx 0).pair Code.second).pair ((hx 1).pair hc)
  have ha' : AnalyticOnNhd ℝ (pair rev F) (domain a d) :=
    fun u hu => ((hy 0 u).prod analyticAt_snd).prod ((hy 1 u).prod (han u hu))
  rw [runSet, hf.relation hi hV]
  exact DefMap.image (A.graph ha' hc')

def saddle (l : ℝ) (B : Plane → ℝ) (w : Plane) := -l * w.2 + w.1 * B w

private def saddleArgs (l : ℝ) (u : Args) : Scalar.DArgs :=
  ((u.1.1, u.1.2, l * u.1.2), u.2)

/-- On each sufficiently narrow positive-abscissa strip, all transports in
the prepared hyperbolic field are definable, jointly in both endpoints. -/
theorem saddle_runs (h : Supply T) {l : ℝ} (hl : 0 < l) {B : Plane → ℝ}
    (ha : AnalyticAt ℝ B 0) :
    ∃ e > (0 : ℝ), ∀ d ∈ Ioo 0 e, ∃ b > (0 : ℝ), ∀ a ∈ Ioo 0 b,
      Definable T (runSet (field false (saddle l B)) (region a d)) := by
  let f := fun w : Plane => w.1 * B w
  have hf : AnalyticAt ℝ f 0 := analyticAt_fst.mul ha
  let V := saddle l B
  have hv : AnalyticAt ℝ V 0 := (analyticAt_const.mul analyticAt_snd).add hf
  obtain ⟨e, he, hr⟩ := inward_small hv hl (fun z => by simp [V, saddle])
  obtain ⟨c, hc, hm, han, hcode, _⟩ := Scalar.d_endpoint h hf
  refine ⟨min e c, lt_min he hc, fun d hd => ?_⟩
  obtain ⟨b, hb, hs⟩ := hr d ⟨hd.1, hd.2.trans_le (min_le_left _ _)⟩
  refine ⟨min b c, lt_min hb hc, fun a ha' => ?_⟩
  obtain ⟨hin, hV⟩ := hs a ⟨ha'.1, ha'.2.trans_le (min_le_left _ _)⟩
  let g := saddleArgs l
  have hg : Code T (domain a d) g :=
    (Code.first.fst.pair (Code.first.snd.pair ((Code.const l).mul Code.first.snd))).pair Code.second
  have hga (u : Args) : AnalyticAt ℝ g u := by
    have hL : AnalyticAt ℝ (fun w : Args => w.1.2) u := analyticAt_snd.comp analyticAt_fst
    exact ((analyticAt_fst.comp analyticAt_fst).prod (hL.prod (analyticAt_const.mul hL))).prod
      analyticAt_snd
  have hgm : MapsTo g (domain a d) (Scalar.dDomain c) := by
    intro u hu
    refine ⟨⟨?_, hu.1.2, mul_pos hl hu.1.2⟩, hu.2.trans (hd.2.trans_le (min_le_right _ _))⟩
    change |u.1.1| < c
    rw [abs_of_pos hu.1.1.1]
    exact hu.1.1.2.trans (ha'.2.trans_le (min_le_right _ _))
  have ht : Transfers false V a d (fun u => Scalar.dEndpoint f (g u)) := by
    intro u hu
    have hz := solves (hm (hgm hu))
    let z := solution (Scalar.dModel f).F (Scalar.input (g u))
    refine ⟨z, hz.1, rfl, fun t ht => (hz.2 t ht).1.congr_deriv ?_⟩
    change (Scalar.dModel f).F (Scalar.args (u.1.1, u.1.2, l*u.1.2), t, z t) =
      u.1.2 * V (xval false u.1.1 u.1.2 t, z t)
    rw [Scalar.d_equation]
    simp [f, xval, layer, side, V, saddle]
    ring
  exact ht.definable hin hV ha'.1 hd.1 (hcode.comp hg hgm)
    (fun u hu => (han _ (hgm hu)).comp (hga u))

theorem saddle_local (h : Supply T) {l : ℝ} (hl : 0 < l) {B : Plane → ℝ}
    (ha : AnalyticAt ℝ B 0) : Local T (field false (saddle l B)) := by
  let X := field false (saddle l B)
  have hf : Side T X := saddle_runs h hl ha
  have he : reflect X = field false (saddle l (fun p => -B (flipX p))) := by
    funext p
    simp [X, field, sign, reflect, saddle]
  have hg : Side T (reflect X) := by
    rw [he]
    exact saddle_runs h hl (ha.comp_of_eq (flipX.analyticAt 0) (map_zero _)).neg
  exact local_of_sides (f := id) hf hg (fun _ => analyticAt_id) rfl
    (fun _ => by simp [field, sign]) hl (fun _ => by simp [field, saddle])

/-- The chart and the positive unit come from the prior Dulac preparation
proof. No condition is imposed on the ratio of the eigenvalues. -/
theorem diagonal_saddle_local (h : Supply T) {X : Plane → Plane} {a b : ℝ}
    (hX : Saddle.Diagonal X a b) : Local T X := by
  obtain ⟨C, u, g, hu, ha, hg, he⟩ := hX.prepare
  let B := fun p : Plane => -(b/a)*p.2*p.2*g p
  have hb : AnalyticAt ℝ B 0 := ((analyticAt_const.mul analyticAt_snd).mul analyticAt_snd).mul hg
  have hl := saddle_local h (div_pos hX.bpos hX.apos) hb
  apply Local.pullback C
  apply hl.unit hu (ha.trans_ne hX.apos.ne')
  filter_upwards [he] with p hp
  rw [hp.2]
  congr 1
  simp [B, field, sign, saddle]
  ring

end DulacOmin.Transport
