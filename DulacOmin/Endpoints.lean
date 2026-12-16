module

public import DulacOmin.EndpointsCompact
public import DulacOmin.EndpointsDomains

@[expose] public section

/-!
# The two scalar endpoint families

The first coordinate is the amplitude. The initial ordinate is the last
coordinate. We use the source IVP, with zero ordinary parameters and one
exponential layer. It subtracts the restriction of the analytic kernel to
zero amplitude. This subtraction disappears for a kernel vanishing there.
-/

noncomputable section
open Set Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge

namespace DulacOmin.Scalar

abbrev Plane := ℝ × ℝ
abbrev EmptyParams := Fin 0 → ℝ
abbrev DArgs := (ℝ × Plane) × ℝ
abbrev GArgs := (ℝ × Additive.Params) × ℝ

def model (f : Plane → ℝ) (r : ℝ) (hr : 0 < r) (up : Bool) : Damped EmptyParams 1 where
  layers := ⟨fun _ => up, fun _ => r, fun _ => hr⟩
  weighted := false
  start := false
  lam := 1
  pos := zero_lt_one
  f u := f (u.2.1 0, u.2.2)
  unit _ := 1

def dModel (f : Plane → ℝ) := model f 1 zero_lt_one false

def gField (f : Plane → ℝ) (r : ℝ) (hr : 0 < r) (up : Bool) :=
  let B := model f r hr up
  (Additive.kernel B.layers up).field B.f

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def args (w : ℝ × P) : EmptyParams × Amplitudes 1 × P := (0, fun _ => w.1, w.2)

def input (w : (ℝ × P) × ℝ) := (args w.1, w.2)

variable {T : Set Atom}

private theorem input_code : Code T univ (input (P := P)) :=
  ((Code.const (0 : EmptyParams)).pair
    ((Code.pi fun _ => Code.first.fst).pair Code.first.snd)).pair Code.second

omit [FiniteDimensional ℝ P] in
private theorem input_analytic (w : (ℝ × P) × ℝ) : AnalyticAt ℝ input w :=
  (analyticAt_const.prod
    ((analyticAt_pi_iff.mpr fun _ => analyticAt_fst.comp analyticAt_fst).prod
      (analyticAt_snd.comp analyticAt_fst))).prod analyticAt_snd

private theorem model_analytic {f : Plane → ℝ} (ha : AnalyticAt ℝ f (0, 0))
    (r : ℝ) (hr : 0 < r) (up : Bool) : AnalyticAt ℝ (model f r hr up).f (0, 0, 0) :=
  ha.comp_of_eq ((analyticAt_pi_iff.mp (analyticAt_fst.comp analyticAt_snd) 0).prod
    (analyticAt_snd.comp analyticAt_snd)) rfl

def dDomain (c : ℝ) : Set DArgs :=
  ({b : ℝ | |b| < c} ×ˢ (Ioi 0 ×ˢ Ioi 0)) ×ˢ {z : ℝ | |z| < c}

def dEndpoint (f : Plane → ℝ) (w : DArgs) := endpoint (dModel f).F (input w)

theorem d_equation (f : Plane → ℝ) (b L W t z : ℝ) :
    (dModel f).F (args (b, L, W), t, z) =
      -W * z + L * (f (b * Real.exp (-L * (1 - t)), z) - f (0, z)) := by
  simp [dModel, model, Damped.F, Damped.model, Damped.encode, Model.field, Model.tensor,
    Model.reset, Box.drop, Profile.val, layer, side, args]

/-- The cap is independent of the positive clocks, including their ratio. -/
theorem d_endpoint (h : Supply T) {f : Plane → ℝ} (ha : AnalyticAt ℝ f (0, 0)) :
    ∃ c : ℝ, 0 < c ∧ MapsTo input (dDomain c) (valid (dModel f).F) ∧
      AnalyticOnNhd ℝ (dEndpoint f) (dDomain c) ∧ Code T (dDomain c) (dEndpoint f) ∧
      Definable T (graphOn (dDomain c) (dEndpoint f)) := by
  have h₁ : rational 1 := ⟨1, by norm_num⟩
  obtain ⟨O, K, ρ, A, hp, _, hc⟩ := h.root (space EmptyParams) (dModel f) rfl
    ⟨fun _ => h₁, h₁⟩ (model_analytic ha _ _ _) analyticAt_const zero_lt_one
  have hm : MapsTo input (dDomain A.cap) (A.domain Domain.whole).U := by
    rintro w ⟨⟨hb, hl, hw⟩, hz⟩
    exact (root_mem A rfl _).mpr ⟨hp, (pi_norm_lt_iff A.pos).mpr (fun _ => hb), hl, hw, hz⟩
  have hv : MapsTo input (dDomain A.cap) (valid (dModel f).F) := by
    intro w hw
    exact (dModel f).encoded_valid (A.solves (Model.domain_sub O A.subset A.pos
      ((A.mem_domain Domain.whole _).mp (hm hw)).1))
  have han : AnalyticOnNhd ℝ (dEndpoint f) (dDomain A.cap) :=
    fun w hw => (analytic_endpoint (hv hw)).comp (input_analytic w)
  have he : Code T (dDomain A.cap) (dEndpoint f) :=
    hc.comp (input_code.mono (subset_univ _)) hm
  let C : Chart T (dDomain A.cap) :=
    ((Chart.symmInterval A.pos).prod ((Chart.ray 0).prod (Chart.ray 0))).prod
      (Chart.symmInterval A.pos)
  exact ⟨A.cap, A.pos, hv, han, he, C.graph han he⟩

def gDomain (a c q d : ℝ) : Set GArgs :=
  ({b : ℝ | |b| < a} ×ˢ {w | q < w.1 ∧ w.1 < w.2.1 ∧ |w.2.2| < d}) ×ˢ {z : ℝ | |z| < c}

def gEndpoint (f : Plane → ℝ) (r : ℝ) (hr : 0 < r) (up : Bool) (w : GArgs) :=
  endpoint (gField f r hr up) (input w)

theorem g_equation (f : Plane → ℝ) (r : ℝ) (hr : 0 < r) (up : Bool)
    (b : ℝ) (v : Additive.Params) (hq : 0 < v.1) (t z : ℝ) :
    gField f r hr up (args (b, v), t, z) =
      -Additive.span v * (Additive.point up v t + v.2.2 * v.1) * z +
        Additive.slope up (Additive.span v) *
          (f (b * (Additive.point up v t / v.1) ^ (-r), z) - f (0, z)) := by
  have he : (Additive.point up v t / v.1) ^ (-r) = layer up r (Additive.span v) t := by
    rw [Additive.point, Additive.lower, mul_div_cancel_left₀ _ hq.ne',
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, layer]
    congr 1
    ring
  rw [he]
  simp [gField, args, Additive.kernel, Residual.field, Additive.rescale, Additive.delta,
    Additive.lower, model, Profile.val]
  ring

/-- Both traversals use the same base at the lower action. The upper input
is the corrected action, while the velocity uses the uncorrected action. -/
theorem g_endpoint (h : Supply T) {f : Plane → ℝ} (ha : AnalyticAt ℝ f (0, 0))
    {r : ℝ} (hr : 0 < r) (hℚ : rational r) (up : Bool) :
    ∃ a c q d : ℝ, 0 < a ∧ 0 < c ∧ 0 < q ∧ 0 < d ∧ d < 1/2 ∧
      MapsTo input (gDomain a c q d) (valid (gField f r hr up)) ∧
      AnalyticOnNhd ℝ (gEndpoint f r hr up) (gDomain a c q d) ∧
      Code T (gDomain a c q d) (gEndpoint f r hr up) ∧
      Definable T (graphOn (gDomain a c q d) (gEndpoint f r hr up)) := by
  obtain ⟨O, K, ρ, A, hp, _, hc⟩ := h.large (space EmptyParams) (model f r hr up).toBox up
    (fun _ => hℚ) (model_analytic ha r hr up)
  let q := A.low + 1
  let d := A.width / 2
  let U := gDomain A.amplitude A.G.cap q d
  have hd : 0 < d := half_pos A.pos
  have hq : 0 < q := add_pos_of_nonneg_of_pos A.nonneg zero_lt_one
  have hm : MapsTo input U A.domain.U := by
    rintro w ⟨⟨hb, hl, hu, hw⟩, hz⟩
    refine (Additive.mem_inputBox O A.positive A.G.pos _).mpr
      ⟨hp, (pi_norm_lt_iff A.positive).mpr (fun _ => hb), ?_, hz⟩
    exact (Additive.mem_domain _ _ A.pos.le).mpr
      ⟨(lt_add_one _).trans hl, hu, hw.trans (half_lt_self A.pos)⟩
  have hv : MapsTo input U (valid (gField f r hr up)) := by
    intro w hw
    obtain ⟨hk, hb, hz, hu⟩ := (Additive.mem_inputBox O A.positive A.G.pos _).mp (hm hw)
    exact (Additive.solve _ up A.G (Additive.corner A.nonneg A.pos.le A.small hz)
      (A.subset hk) hb.le hu.le).1
  have han : AnalyticOnNhd ℝ (gEndpoint f r hr up) U :=
    fun w hw => (analytic_endpoint (hv hw)).comp (input_analytic w)
  have he : Code T U (gEndpoint f r hr up) := hc.comp (input_code.mono (subset_univ _)) hm
  let C : Chart T U :=
    ((Chart.symmInterval A.positive).prod (Chart.actions q hd)).prod (Chart.symmInterval A.G.pos)
  exact ⟨_, _, q, d, A.positive, A.G.pos, hq, hd, (half_lt_self A.pos).trans_le A.small,
    hv, han, he, C.graph han he⟩

end DulacOmin.Scalar
