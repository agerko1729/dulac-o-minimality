module

public import DulacOmin.EndpointsSaddle

@[expose] public section

/-!
# Positive-time passages in the saddle-node pole coordinate

The scalar equation has principal part
`s*(-k/X^(k+1) + c/X)*z`. In logarithmic time, the independent data are
`q=b⁻ᵏ`, `U=kL`, `δ=-c/(kq)` and `p₊=q*exp(U)+δ*q*U`.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16.Interior Hilbert16.Interior.Bridge

namespace DulacOmin.Transport

def nodeNumerator (rev : Bool) (k : ℕ) (c : ℝ) (B : Plane → ℝ) (p : Plane) :=
  (-(k:ℝ) + c * p.1^k) * p.2 + sign rev * p.1^(k+1) * B p

def node (rev : Bool) (k : ℕ) (c : ℝ) (B : Plane → ℝ) (p : Plane) :=
  nodeNumerator rev k c B p / p.1^k

def nodeActions (k : ℕ) (c b L : ℝ) : Additive.Params :=
  let q := (b^k)⁻¹
  let δ := (-c / (k:ℝ)) * b^k
  (q, q * Additive.advance δ (k * L), δ)

def nodeArgs (k : ℕ) (c : ℝ) (u : Args) : Scalar.GArgs :=
  ((u.1.1, nodeActions k c u.1.1 u.1.2), u.2)

variable {k : ℕ} {c b L : ℝ}

theorem node_actions (hk : 0 < k) (hb : 0 < b) (hl : 0 < L)
    (hd : |(-c/(k:ℝ)) * b^k| < 1/2) :
    let v := nodeActions k c b L
    v.1 < v.2.1 ∧ Additive.span v = (k:ℝ)*L := by
  let d := -c/(k:ℝ)*b^k
  have hq := inv_pos.mpr (pow_pos hb k)
  have hu : 0 < (k:ℝ)*L := mul_pos (Nat.cast_pos.mpr hk) hl
  have hi : (k:ℝ)*L ∈ Additive.branch := Additive.zero_mem.trans hu
  have hs : -(1/2:ℝ) < d := (abs_lt.mp hd).1
  have ha := Additive.advance_mono hs Additive.zero_mem hi hu
  have ha' : 1 < Additive.advance d ((k:ℝ)*L) := by simpa [Additive.advance] using ha
  refine ⟨lt_mul_of_one_lt_right hq ha', ?_⟩
  apply Additive.agrees hs hi
  exact (mul_div_cancel_left₀ _ hq.ne').symm

private theorem node_point (rev : Bool) (t : ℝ) (hs : Additive.span (nodeActions k c b L) = k*L) :
    Additive.point rev (nodeActions k c b L) t = ((xval rev b L t)^k)⁻¹ := by
  rw [Additive.point, hs]
  change (b^k)⁻¹ * Real.exp (_ * side rev t) = ((b * Real.exp (-(1*L)*side rev t))^k)⁻¹
  rw [mul_pow, mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg]
  congr 2
  ring

private theorem node_eq (rev : Bool) (B : Plane → ℝ) (hk : 0 < k) (hb : 0 < b) (hl : 0 < L)
    (hd : |(-c/(k:ℝ))*b^k| < 1/2) (t z : ℝ) :
    Scalar.gField (fun p => -p.1 / (k:ℝ) * B p) (1/(k:ℝ))
      (one_div_pos.mpr (Nat.cast_pos.mpr hk)) rev
      (Scalar.args (b,nodeActions k c b L), t, z) =
      L * node rev k c B (xval rev b L t,z) := by
  have hk₀ : (k:ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  let v := nodeActions k c b L
  let x := xval rev b L t
  have hx : 0 < x := mul_pos hb (layer_positive ..)
  have hs : Additive.span v = k*L := (node_actions hk hb hl hd).2
  have hy : b * layer rev (1/(k:ℝ)) (Additive.span v) t = x := by
    rw [hs, layer, show 1/(k:ℝ) * ((k:ℝ)*L) = 1*L by field_simp]
    rfl
  have hv : Additive.point rev v t = (x^k)⁻¹ := node_point rev t hs
  have hd' : Additive.delta v * Additive.lower v = -c/(k:ℝ) := by
    change (-c / (k:ℝ)) * b^k * (b^k)⁻¹ = _
    rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hb.ne'), mul_one]
  simp only [Scalar.gField, Scalar.args, Additive.kernel, Residual.field, Additive.rescale,
    Scalar.model, Profile.val, ↓reduceIte, Pi.zero_apply, neg_zero, zero_div, zero_mul, sub_zero]
  change Additive.slope rev (Additive.span v) * (-(b * layer rev (1/(k:ℝ)) (Additive.span v) t) /
    (k:ℝ) * B (b * layer rev (1/(k:ℝ)) (Additive.span v) t,z)) -
    Additive.span v * (Additive.point rev v t + Additive.delta v * Additive.lower v) * z =
    L * node rev k c B (x,z)
  rw [hy, hv, hd', hs]
  cases rev <;> simp [Additive.slope, node, nodeNumerator, sign, pow_succ] <;>
    field_simp <;> ring

private theorem node_small (c : ℝ) (hk : 0 < k) {q d : ℝ} (hq : 0 < q) (hd : 0 < d) :
    ∃ e > (0 : ℝ), ∀ b ∈ Ioo 0 e, q < (b^k)⁻¹ ∧ |(-c/(k:ℝ))*b^k| < d := by
  have h : ∀ᶠ x : ℝ in 𝓝 0, x^k < q⁻¹ ∧ |(-c/(k:ℝ))*x^k| < d := by
    have hp : ContinuousAt (fun x : ℝ => x^k) 0 := continuousAt_id.pow k
    exact (hp.eventually_lt continuousAt_const (by simpa [hk.ne'] using inv_pos.mpr hq)).and
      ((continuousAt_const.mul hp).abs.eventually_lt continuousAt_const (by simpa [hk.ne'] using hd))
  obtain ⟨e, he, hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨e, he, fun b hb => ?_⟩
  have hv := hs (mem_ball_zero_iff.mpr (show ‖b‖ < e by simpa [abs_of_pos hb.1] using hb.2))
  exact ⟨(lt_inv_comm₀ hq (pow_pos hb.1 k)).mpr hv.1, hv.2⟩

variable {T : Set Atom} {a d : ℝ}

private theorem node_code (k : ℕ) (c : ℝ) : Code T (domain a d) (nodeArgs k c) := by
  have hb (i : ℕ) : Code T (domain a d) (fun u => u.1.1^i) := by
    induction i with
    | zero => simpa using Code.const (T := T) (U := domain a d) (1:ℝ)
    | succ i ih => simpa only [pow_succ] using ih.mul Code.first.fst
  have hq := (hb k).inv (fun u hu => pow_ne_zero _ hu.1.1.1.ne')
  have hδ := (Code.const (-c/(k:ℝ))).mul (hb k)
  have hL : Code T (domain a d) (fun u => (k:ℝ)*u.1.2) := (Code.const (k:ℝ)).mul Code.first.snd
  exact (Code.first.fst.pair (hq.pair ((hq.mul (hL.exp.add (hδ.mul hL))).pair hδ))).pair Code.second

private theorem node_analytic (k : ℕ) (c : ℝ) : AnalyticOnNhd ℝ (nodeArgs k c) (domain a d) := by
  intro u hu
  have hb : AnalyticAt ℝ (fun w : Args => w.1.1) u := analyticAt_fst.comp analyticAt_fst
  have hq := (hb.fun_pow k).inv (pow_ne_zero _ hu.1.1.1.ne')
  have hδ : AnalyticAt ℝ (fun w : Args => (-c/(k:ℝ))*w.1.1^k) u :=
    analyticAt_const.mul (hb.fun_pow k)
  have hL : AnalyticAt ℝ (fun w : Args => (k:ℝ)*w.1.2) u :=
    analyticAt_const.mul (analyticAt_snd.comp analyticAt_fst)
  exact (hb.prod (hq.prod ((hq.mul (hL.rexp'.add (hδ.mul hL))).prod hδ))).prod analyticAt_snd

/-- Joint directional orbit relation in the prepared pole coordinate. -/
theorem node_runs (h : Supply T) (rev : Bool) (hk : 0 < k) (c : ℝ) {B : Plane → ℝ}
    (ha : AnalyticAt ℝ B 0) :
    ∃ e > (0 : ℝ), ∀ d ∈ Ioo 0 e, ∃ b > (0 : ℝ), ∀ a ∈ Ioo 0 b,
      Definable T (runSet (field rev (node rev k c B)) (region a d)) := by
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hr : 0 < 1/(k:ℝ) := one_div_pos.mpr hp
  let f := fun w : Plane => -w.1 / (k:ℝ) * B w
  have hf : AnalyticAt ℝ f 0 := (analyticAt_fst.neg.div_const).mul ha
  let V := node rev k c B
  let W := nodeNumerator rev k c B
  have hv : AnalyticAt ℝ W 0 :=
    ((analyticAt_const.add (analyticAt_const.mul (analyticAt_fst.fun_pow k))).mul analyticAt_snd).add
      ((analyticAt_const.mul (analyticAt_fst.fun_pow (k+1))).mul ha)
  obtain ⟨e, he, hreg⟩ := inward_small hv hp (fun z => by simp [W, nodeNumerator, hk.ne'])
  obtain ⟨A, D, q, δ, hA, hD, hq, hδ, hδ', hm, han, hcode, _⟩ :=
    Scalar.g_endpoint h hf hr ⟨1/(k:ℚ), by simp⟩ rev
  obtain ⟨e', he', hsmall⟩ := node_small c hk hq hδ
  refine ⟨min e D, lt_min he hD, fun d hd => ?_⟩
  obtain ⟨b, hb, hs⟩ := hreg d ⟨hd.1, hd.2.trans_le (min_le_left _ _)⟩
  refine ⟨min b (min A e'), lt_min hb (lt_min hA he'), fun a ha' => ?_⟩
  obtain ⟨hin, hW⟩ := hs a ⟨ha'.1, ha'.2.trans_le (min_le_left _ _)⟩
  have hi : Inward V a d := fun x hx r hr' =>
    ⟨div_neg_of_neg_of_pos (hin x hx r hr').1 (pow_pos hx.1 _),
      div_pos (hin x hx r hr').2 (pow_pos hx.1 _)⟩
  have hV : AnalyticOnNhd ℝ V (region a d) := fun x hx =>
    (hW _ hx).div (analyticAt_fst.fun_pow k) (pow_ne_zero _ hx.1.1.ne')
  let g := nodeArgs k c
  have hgm : MapsTo g (domain a d) (Scalar.gDomain A D q δ) := by
    intro u hu
    have ha'' := hu.1.1.2.trans (ha'.2.trans_le (min_le_right _ _))
    obtain ⟨h₁, h₂⟩ := hsmall _ ⟨hu.1.1.1, ha''.trans_le (min_le_right _ _)⟩
    refine ⟨⟨?_, h₁, (node_actions hk hu.1.1.1 hu.1.2 (h₂.trans hδ')).1, h₂⟩,
      hu.2.trans (hd.2.trans_le (min_le_right _ _))⟩
    change |u.1.1| < A
    rw [abs_of_pos hu.1.1.1]
    exact ha''.trans_le (min_le_left _ _)
  have ht : Transfers rev V a d (fun u => Scalar.gEndpoint f _ hr rev (g u)) := by
    intro u hu
    have hz := solves (hm (hgm hu))
    let z := solution (Scalar.gField f _ hr rev) (Scalar.input (g u))
    refine ⟨z, hz.1, rfl, fun t ht => (hz.2 t ht).1.congr_deriv ?_⟩
    exact node_eq rev B hk hu.1.1.1 hu.1.2 ((hgm hu).1.2.2.2.trans hδ') t (z t)
  exact ht.definable hi hV ha'.1 hd.1 (hcode.comp (node_code k c) hgm)
    (fun u hu => (han _ (hgm hu)).comp (node_analytic k c u hu))

end DulacOmin.Transport
