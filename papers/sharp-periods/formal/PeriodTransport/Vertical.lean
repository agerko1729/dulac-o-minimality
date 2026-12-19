module

public import PeriodTransport.Deficit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integration by parts for the singular density
-/

namespace SharpPeriods.Transport

open Set MeasureTheory Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Error bound for transported integrals

Both the change in the density and the error in each logarithmic
slope are bounded by the mass deficit.
-/

section Correction

variable {m q : ℕ} {K : Set (Space m)} {P : Labels m q}

def corrected (P : Labels m q) (n : ℕ) (g : Space m → ℝ) (h : Labels m q) (x : Space m) :=
  g x + ∑ i, error (eps n) (P i x) * h i x

def budget (g : Space m → ℝ) (h : Labels m q) (x : Space m) := |g x| + ∑ i, |h i x|

variable {g : Space m → ℝ} {h : Labels m q}

theorem continuous_budget (hg : Continuous g) (hh : ∀ i, Continuous (h i)) :
    Continuous (budget g h) :=
  hg.abs.add (continuous_finsetSum _ fun i _ => (hh i).abs)

theorem continuous_corrected (hp : ∀ i, Continuous (P i)) (hg : Continuous g)
    (hh : ∀ i, Continuous (h i)) (n : ℕ) : Continuous (corrected P n g h) := by
  have he := eps_pos n
  exact hg.add (continuous_finsetSum _ fun i _ =>
    (continuous_const.div (((hp i).pow 2).add continuous_const) (fun x => show P i x ^ 2 + eps n ≠ 0 by positivity)).mul (hh i))

theorem corrected_pointwise (n : ℕ) (x : Space m) :
    |corrected P n g h x * rho P n x - g x * density P x| ≤
      budget g h x * (density P x - rho P n x) := by
  let r := rho P n x
  let d := density P x
  let e i := error (eps n) (P i x)
  have hr : 0 ≤ r := (rho_range P n x).1
  have hd : d ≥ r := (rho_range P n x).2
  have h₁ : |g x * (r - d)| = |g x| * (d - r) := by
    rw [abs_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hd)]
  have h₂ (i) : |e i * h i x * r| ≤ |h i x| * (d-r) := by
    have hpos : 0 ≤ e i := (error_range (eps_pos n) _).1
    rw [abs_mul,abs_mul,abs_of_nonneg hpos,abs_of_nonneg hr]
    calc
      _ = |h i x| * (r * e i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rho_error P n i x) (abs_nonneg _)
  have he : corrected P n g h x * r - g x * d = g x * (r-d) + ∑ i, e i * h i x * r := by
    rw [← Finset.sum_mul]
    unfold corrected e
    ring
  change |corrected P n g h x * r - g x * d| ≤ budget g h x * (d - r)
  rw [he,budget,add_mul,Finset.sum_mul]
  refine (abs_add_le _ _).trans (add_le_add h₁.le ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  exact Finset.sum_le_sum fun i _ => h₂ i

theorem corrected_bound (hk : IsCompact K) (hp : ∀ i, ContDiff ℝ 1 (P i))
    (hi : IntegrableOn (density P) K) (hg : Continuous g) (hh : ∀ i, Continuous (h i))
    {M : ℝ} (hM : ∀ x ∈ K, budget g h x ≤ M) (n : ℕ) :
    |approx K P n (corrected P n g h) - moment K P g| ≤ M * deficit K P n := by
  have hr := (rho_smooth P hp n).continuous
  have h₁ : IntegrableOn (fun x => corrected P n g h x * rho P n x) K :=
    ((continuous_corrected (fun i => (hp i).continuous) hg hh n).mul hr).continuousOn.integrableOn_compact hk
  have h₂ := integrable_moment hk hi hg
  have h₃ : IntegrableOn (fun x => density P x - rho P n x) K :=
    hi.sub (hr.continuousOn.integrableOn_compact hk)
  unfold approx moment deficit
  rw [← integral_sub h₁ h₂, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (setIntegral_mono_on (h₁.sub h₂).abs (h₃.const_mul M) hk.measurableSet ?_)
  exact fun x hx => (corrected_pointwise n x).trans
    (mul_le_mul_of_nonneg_right (hM x hx) (sub_nonneg.mpr (rho_range P n x).2))

end Correction

/-!
## Integration by parts for the singular density
-/

section Vertical

variable {m q : ℕ} {K : Set (Space m)} {P v : Labels m q}

def potential (b : Field m) (c : Labels m q) (x : Space m) := divg b x - (1/2)*∑ i, c i x

def transport (b : Field m) (c : Labels m q) (f f' : Space m → ℝ) (x : Space m) :=
  f' x + act b f x + f x * potential b c x

def noise (f : Space m → ℝ) (c : Labels m q) : Labels m q :=
  fun i x => 2*f x*c i x

theorem transport_continuous (L : Lift K P v) {f f' : Space m → ℝ}
    (hf : ContDiff ℝ 1 f) (hd : Continuous f') : Continuous (transport L.b L.c f f') :=
  (hd.add (act_continuous (fun k => (L.smooth k).continuous) hf)).add
    (hf.continuous.mul ((divg_continuous L.smooth).sub
      (continuous_const.mul (continuous_finsetSum _ fun i _ => L.cont i))))

theorem noise_continuous (L : Lift K P v) {f : Space m → ℝ}
    (hf : Continuous f) (i : Fin q) : Continuous (noise f L.c i) :=
  (continuous_const.mul hf).mul (L.cont i)

theorem corrected_transport (b : Field m) (c : Labels m q) (f f' : Space m → ℝ)
    (P : Labels m q) (n : ℕ) (x : Space m) :
    corrected P n (transport b c f f') (noise f c) x =
      f' x + act b f x + f x * (divg b x + ∑ i, beta P n i x * c i x) := by
  have he : f x * ∑ i, beta P n i x * c i x =
      f x * (-(1/2) * ∑ i, c i x) + ∑ i, error (eps n) (P i x) * noise f c i x := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold beta elasticity noise
    ring
  unfold corrected transport potential
  rw [mul_add,he]
  ring

theorem deficit_limit (hk : IsCompact K) (hp : ∀ i, ContDiff ℝ 1 (P i))
    (hi : IntegrableOn (density P) K) : Tendsto (deficit K P) atTop (𝓝 0) := by
  have h := approx_limit hk hp hi (f := fun _ => (1 : ℝ)) continuous_const
  have he (n) : deficit K P n = moment K P (fun _ => 1) - approx K P n (fun _ => 1) := by
    unfold deficit moment approx
    simp only [one_mul]
    exact integral_sub hi ((rho_smooth P hp n).continuous.continuousOn.integrableOn_compact hk)
  rw [funext he]
  simpa using h.const_sub (moment K P fun _ => 1)

theorem vertical_moment (hk : IsCompact K) (hp : ∀ i, ContDiff ℝ 1 (P i))
    (ha : Away K P) (hi : IntegrableOn (density P) K) (L : Lift K P 0)
    {f : Space m → ℝ} (hf : ContDiff ℝ 1 f) :
    moment K P (transport L.b L.c f 0) = 0 := by
  let g := transport L.b L.c f 0
  let h := noise f L.c
  have hg : Continuous g := transport_continuous L hf continuous_const
  have hh : ∀ i, Continuous (h i) := noise_continuous L hf.continuous
  have hz (n : ℕ) : approx K P n (corrected P n g h) = 0 := by
    let D := ordinary hp ha n
    have hd := integral_divergence hk (D.smooth.mul hf) (D.vanishes.mul f) L.smooth
    rw [← hd]
    apply setIntegral_congr_fun hk.measurableSet
    intro x hx
    change corrected P n _ _ x * D.value x =
      act L.b (fun y => D.value y * f y) x + D.value x * f x * divg L.b x
    rw [act_mul D.smooth hf,D.action L x hx]
    unfold g h
    rw [corrected_transport]
    change (0 + _ + f x * (divg L.b x + ∑ i, D.slope i x * L.c i x)) * _ = _
    ring
  obtain ⟨M,hM⟩ := hk.bddAbove_image (continuous_budget hg hh).continuousOn
  have est (n) : |moment K P g| ≤ M * deficit K P n := by
    have h₁ := corrected_bound hk hp hi hg hh (fun x hx => hM ⟨x,hx,rfl⟩) n
    simpa [hz] using h₁
  have h₁ := ge_of_tendsto ((deficit_limit hk hp hi).const_mul M) (.of_forall est)
  rw [mul_zero] at h₁
  exact abs_nonpos_iff.mp h₁

theorem vertical_ibp (hk : IsCompact K) (hp : ∀ i, ContDiff ℝ 1 (P i))
    (ha : Away K P) (hu : ∀ j, Nonempty (Lift K P (unit m j))) (L : Lift K P 0) :
    moment K P (potential L.b L.c) = 0 := by
  have h := vertical_moment hk hp ha (integrable_density hk hp ha hu) L
    (f := fun _ => (1 : ℝ)) contDiff_const
  have he : transport L.b L.c (fun _ => 1) 0 = potential L.b L.c := by
    funext x; simp [transport,act]
  rwa [he] at h

end Vertical

end
end SharpPeriods.Transport
