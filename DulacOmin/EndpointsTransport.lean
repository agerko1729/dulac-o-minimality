module

public import DulacOmin.EndpointsTime
public import Hilbert16.Interior.Layer

@[expose] public section

/-!
# From scalar endpoints to positive-time orbit segments

The horizontal speed is normalized to plus or minus the abscissa.
The length of the resulting time interval is an existential parameter.
Inward inequalities keep the ordinate in the prescribed open strip.
The barrier argument follows Alex Gerko's [`solution_of_barrier`](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Hilbert16/Interior/Bounds.lean).
-/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface Hilbert16.Interior

namespace DulacOmin.Transport

/-- The graph of the actual positive-time passage relation in an open set. -/
def runSet (X : Plane → Plane) (U : Set Plane) : Set (Plane × Plane) :=
  {w | Runs X U w.1 w.2}

def sign (rev : Bool) : ℝ := if rev then -1 else 1
def xval (rev : Bool) (b L t : ℝ) := b * layer rev 1 L t
def region (a d : ℝ) : Set Plane := Ioo 0 a ×ˢ {z | |z| < d}
def field (rev : Bool) (V : Plane → ℝ) (p : Plane) := (sign rev * p.1, V p)

abbrev Args := (ℝ × ℝ) × ℝ

def domain (a d : ℝ) : Set Args := (Ioo 0 a ×ˢ Ioi 0) ×ˢ {z | |z| < d}

def pair (rev : Bool) (F : Args → ℝ) (u : Args) : Plane × Plane :=
  ((xval rev u.1.1 u.1.2 0, u.2), (xval rev u.1.1 u.1.2 1, F u))

theorem xmem (rev : Bool) {b L t a : ℝ} (hb : b ∈ Ioo 0 a) (hL : 0 < L)
    (ht : t ∈ Time) : xval rev b L t ∈ Ioo 0 a :=
  ⟨mul_pos hb.1 (layer_positive ..),
    (mul_le_of_le_one_right hb.1.le (layer_le_one rev zero_le_one hL.le ht)).trans_lt hb.2⟩

theorem xder (rev : Bool) (b L t : ℝ) :
    HasDerivAt (xval rev b L) (L * (sign rev * xval rev b L t)) t := by
  refine ((layer_deriv rev 1 L t).const_mul b).congr_deriv ?_
  cases rev <;> simp [xval, sign] <;> ring

/-- The strict inequalities are needed only on the outer half of the strip. -/
def Inward (V : Plane → ℝ) (a d : ℝ) : Prop :=
  ∀ x ∈ Ioo 0 a, ∀ r ∈ Ico (d/2) d, V (x, r) < 0 ∧ 0 < V (x, -r)

/-- After fixing any sufficiently small height, the width can be chosen
independently of the starting abscissa and the time of passage. -/
theorem inward_small {V : Plane → ℝ} (hV : AnalyticAt ℝ V 0) {l : ℝ} (hl : 0 < l)
    (he : ∀ z, V (0,z) = -l*z) :
    ∃ e > (0 : ℝ), ∀ d ∈ Ioo 0 e, ∃ b > (0 : ℝ), ∀ a ∈ Ioo 0 b,
      Inward V a d ∧ AnalyticOnNhd ℝ V (region a d) := by
  obtain ⟨e, he', ha⟩ := Metric.mem_nhds_iff.mp hV.eventually_analyticAt
  have han {x z : ℝ} (hx : |x| < e) (hz : |z| < e) : AnalyticAt ℝ V (x,z) :=
    ha (mem_ball_zero_iff.mpr (max_lt hx hz))
  refine ⟨e, he', fun d hd => ?_⟩
  have hi : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ r ∈ Icc (d/2) d, V (x,r) < 0 ∧ 0 < V (x,-r) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r hr
    have hp := (half_pos hd.1).trans_le hr.1
    have hu := hr.2.trans_lt hd.2
    have h₁ : AnalyticAt ℝ V (0,r) := han (by simpa) (by simpa [abs_of_pos hp])
    have h₂ : AnalyticAt ℝ V (0,-r) := han (by simpa) (by simpa [abs_of_pos hp])
    have h₃ : V (0,r) < 0 := by rw [he]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hl) hp
    have h₄ : 0 < V (0,-r) := by rw [he, neg_mul_neg]; exact mul_pos hl hp
    exact (h₁.continuousAt.eventually_lt continuousAt_const h₃).and
      ((continuousAt_fst.prodMk continuousAt_snd.neg).eventually
        (continuousAt_const.eventually_lt h₂.continuousAt h₄))
  obtain ⟨b, hb, hs⟩ := Metric.mem_nhds_iff.mp hi
  refine ⟨min e b, lt_min he' hb, fun a ha' => ⟨?_, ?_⟩⟩
  · intro x hx r hr
    exact hs (mem_ball_zero_iff.mpr (by simpa [abs_of_pos hx.1] using
      (hx.2.trans_le (ha'.2.le.trans (min_le_right _ _))))) r ⟨hr.1, hr.2.le⟩
  rintro ⟨x,z⟩ ⟨hx,hz⟩
  exact han (by rw [abs_of_pos hx.1]; exact hx.2.trans_le (ha'.2.le.trans (min_le_left _ _)))
    (hz.trans hd.2)

private theorem bound {z z' : ℝ → ℝ} {r : ℝ}
    (hd : ∀ t ∈ Time, HasDerivAt z (z' t) t) (h₀ : z 0 ≤ r)
    (hi : ∀ t ∈ Time, z t = r → z' t < 0) : ∀ t ∈ Time, z t ≤ r :=
  fun _ ht => image_le_of_deriv_right_lt_deriv_boundary'
    (fun t h => (hd t h).continuousAt.continuousWithinAt)
    (fun t h => (hd t (Ico_subset_Icc_self h)).hasDerivWithinAt) h₀
    continuousOn_const (fun t _ => (hasDerivAt_const t r).hasDerivWithinAt)
    (fun t h => hi t (Ico_subset_Icc_self h)) ht

variable {a d : ℝ} {rev : Bool} {V : Plane → ℝ} {F : Args → ℝ}

/-- An IVP certificate in logarithmic time with explicit endpoints. -/
def Transfers (rev : Bool) (V : Plane → ℝ) (a d : ℝ) (F : Args → ℝ) : Prop :=
  ∀ u ∈ domain a d, ∃ z : ℝ → ℝ, z 0 = u.2 ∧ z 1 = F u ∧
    ∀ t ∈ Time, HasDerivAt z (u.1.2 * V (xval rev u.1.1 u.1.2 t, z t)) t

theorem Transfers.path (hf : Transfers rev V a d F) (hi : Inward V a d)
    {u : Args} (hu : u ∈ domain a d) :
    ∃ γ : ℝ → Plane, γ 0 = (pair rev F u).1 ∧ γ 1 = (pair rev F u).2 ∧
      ∀ t ∈ Time, HasDerivAt γ (u.1.2 • field rev V (γ t)) t ∧ γ t ∈ region a d := by
  obtain ⟨z, h₀, h₁, hd⟩ := hf u hu
  let r := max (d/2) |u.2|
  have hp : 0 < d := (abs_nonneg _).trans_lt hu.2
  have hr : r ∈ Ico (d/2) d := ⟨le_max_left _ _, max_lt (half_lt_self hp) hu.2⟩
  let x := xval rev u.1.1 u.1.2
  have hx (t) (ht : t ∈ Time) := xmem rev hu.1.1 hu.1.2 ht
  have hz : |z 0| ≤ r := h₀.symm ▸ le_max_right (d/2) |u.2|
  have upper := bound hd ((le_abs_self _).trans hz) (fun t ht he => by
    rw [he]; exact mul_neg_of_pos_of_neg hu.1.2 (hi _ (hx t ht) _ hr).1)
  have lower := bound (fun t ht => (hd t ht).neg) ((neg_le_abs _).trans hz) (fun t ht he => by
    rw [show z t = -r by simpa using congrArg Neg.neg he]
    exact neg_neg_of_pos (mul_pos hu.1.2 (hi _ (hx t ht) _ hr).2))
  refine ⟨fun t => (x t, z t), Prod.ext rfl h₀, Prod.ext rfl h₁, fun t ht => ?_⟩
  exact ⟨(xder rev _ _ t).prodMk (hd t ht), hx t ht,
    (abs_le.mpr ⟨neg_le.mp (lower t ht), upper t ht⟩).trans_lt hr.2⟩

theorem exp_end {T s : ℝ} (hT : 0 < T) {x : ℝ → ℝ}
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt x (s * x t) t) :
    x T = x 0 * Real.exp (s*T) := by
  let y := fun t => x 0 * Real.exp (s*t)
  let v := fun z : ℝ × ℝ => s * z.2
  have ha (z : ℝ) : AnalyticAt ℝ v (0,z) := analyticAt_const.mul analyticAt_snd
  have hx (t) (ht : t ∈ Icc 0 T) : GermFlow.Solution v 0 x t := ⟨hd t ht, ha _⟩
  have hy (t) (_ : t ∈ Icc 0 T) : GermFlow.Solution v 0 y t := by
    refine ⟨(((hasDerivAt_id' t).const_mul s).exp.const_mul (x 0)).congr_deriv ?_, ha _⟩
    dsimp [v,y]
    ring
  exact GermFlow.Solution.unique hx hy (by simp [y]) (right_mem_Icc.mpr hT.le)

/-- The image is exactly the physical orbit relation, with no quantification
over trajectories left in the description on the right. -/
theorem Transfers.relation (hf : Transfers rev V a d F) (hi : Inward V a d)
    (ha : AnalyticOnNhd ℝ V (region a d)) :
    {w : Plane × Plane | Runs (field rev V) (region a d) w.1 w.2} =
      pair rev F '' domain a d := by
  ext w
  constructor
  · rintro ⟨T, γ, hT, h₀, h₁, hγ⟩
    have hs := (hγ 0 (left_mem_Icc.mpr hT.le)).2
    have he := (hγ T (right_mem_Icc.mpr hT.le)).2
    let b := if rev then (γ 0).1 else (γ T).1
    have hb : b ∈ Ioo 0 a := by unfold b; split <;> first | exact hs.1 | exact he.1
    let u : Args := ((b,T),(γ 0).2)
    have hu : u ∈ domain a d := ⟨⟨hb, hT⟩, hs.2⟩
    obtain ⟨z, hz₀, hz₁, hz⟩ := hf.path hi hu
    have hx : (γ T).1 = (γ 0).1 * Real.exp (sign rev * T) := by
      apply exp_end (x := fun t => (γ t).1) hT
      intro t ht
      simpa [field] using (hγ t ht).1.hasFDerivAt.fst.hasDerivAt
    have hstart : (pair rev F u).1 = γ 0 := by
      apply Prod.ext
      · cases rev <;> simp [pair, u, b, xval, layer, side, hx, sign, Real.exp_neg,
          (Real.exp_ne_zero T)]
      rfl
    let W := fun p : ℝ × Plane => T • field rev V p.2
    have hW (p) (hp : p ∈ region a d) : AnalyticAt ℝ W (0, p) := by
      have hf' : AnalyticAt ℝ (field rev V) p :=
        (analyticAt_const.mul analyticAt_fst).prod (ha p hp)
      have hc : AnalyticAt ℝ (fun _ : ℝ × Plane => T) (0,p) := analyticAt_const
      exact hc.smul (hf'.comp_of_eq (analyticAt_snd (p := ((0 : ℝ), p))) rfl)
    have hv (t) (ht : t ∈ Time) : GermFlow.Solution W 0 z t := ⟨(hz t ht).1, hW _ (hz t ht).2⟩
    let y := fun t => γ (T*t)
    have hy (t) (ht : t ∈ Time) : GermFlow.Solution W 0 y t := by
      have ht' : T*t ∈ Icc 0 T :=
        ⟨mul_nonneg hT.le ht.1, mul_le_of_le_one_right hT.le ht.2⟩
      refine ⟨?_, hW _ (hγ _ ht').2⟩
      simpa [W, y, Function.comp_def] using (hγ _ ht').1.scomp t ((hasDerivAt_id' t).const_mul T)
    have hh : z 0 = y 0 := by simpa [y] using hz₀.trans hstart
    have hend := GermFlow.Solution.unique hv hy hh (right_mem_Icc.mpr zero_le_one)
    exact ⟨u, hu, Prod.ext (hstart.trans h₀) (by simpa [y, hz₁, h₁] using hend)⟩
  rintro ⟨u, hu, rfl⟩
  obtain ⟨z, hz₀, hz₁, hz⟩ := hf.path hi hu
  change Runs _ _ (pair rev F u).1 (pair rev F u).2
  rw [← hz₀, ← hz₁]
  exact runs_of_speed zero_lt_one continuousOn_const (fun _ _ => hu.1.2)
    (fun t ht => (hz t ht).1) (fun t ht => (hz t ht).2)

end DulacOmin.Transport
