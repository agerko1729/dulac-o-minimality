module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import PeriodAlteration.Direction

@[expose] public section

/-!
# The two elementary blowup maps
-/

namespace SharpPeriods.Alteration

open Set Filter Function Metric
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Coordinatewise power maps and lifting at zero
-/

section Ramify

variable {n k : ℕ}

theorem Regular.vector {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → Space n}
    {x : E} (h : ∀ i, Regular (fun t => f t i) x) : Regular f x := by
  have he : f = fun t => ∑ i, f t i • (Pi.single i 1 : Space n) := by
    ext t j; simp [Pi.single_apply]
  rw [he]
  exact Regular.sum _ fun i _ => (h i).smul (.const _ _)

def powers (k : ℕ) (z : Space n) : Space n := fun i => z i^k

@[simp] theorem powers_zero (h : k ≠ 0) : powers k (0 : Space n) = 0 := by ext; simp [powers,h]

theorem powers_regular (k : ℕ) (z : Space n) : Regular (powers k) z :=
  Regular.vector fun i => ((axis_poly i).regular z).pow k

theorem mon_powers (a : Exp n) (k : ℕ) (z : Space n) :
    mon a (powers k z) = mon (fun i => a i*k) z := by
  apply Finset.prod_congr rfl
  intro i _
  simp only [powers,← pow_mul,mul_comm]

theorem Normal.ramified {g : Space n → ℂ} (hg : Normal g) (hk : k ≠ 0) :
    Normal (fun t => g (powers k t)) := by
  obtain ⟨a,u,hu,hn,he⟩ := hg
  have hh := powers_regular k (0 : Space n)
  have hv : Regular u (powers k 0) := by simpa [hk]
  refine ⟨fun i => a i*k,_,hv.comp hh,by simpa [hk],?_⟩
  have ht : Tendsto (powers k : Space n → Space n) (𝓝 0) (𝓝 0) := by
    simpa [hk] using hh.analytic.continuousAt.tendsto
  filter_upwards [ht.eventually he] with y hy
  simpa only [mon_powers] using hy

theorem powers_derivative (k : ℕ) (x v : Space n) (i : Fin n) :
    fderiv ℂ (powers k) x v i = (k : ℂ)*x i^(k-1)*v i := by
  let a := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i
  have h := fderiv_apply (powers_regular k x).analytic.differentiableAt i
  have he : fderiv ℂ (fun t : Space n => a t ^ k) x v = fderiv ℂ (powers k) x v i :=
    congrArg (fun l : Space n →L[ℂ] ℂ => l v) h
  rw [← he,fderiv_fun_pow k a.differentiableAt,a.fderiv]
  simp [a,nsmul_eq_mul]

theorem powers_dom (hk : k ≠ 0) : Dominant (powers k) (0 : Space n) := by
  apply Dominant.off (mon_regular 1 0).analytic (mon_nonzero 1)
  refine .of_forall fun t ht => Full.of_derivative (powers_regular k t).analytic ?_
  intro u v he
  ext i
  have hi : t i ≠ 0 := fun h => ht (mon_vanish (a := 1) (by simp) h)
  have hh := congrFun he i
  rw [powers_derivative,powers_derivative] at hh
  exact mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hk) (pow_ne_zero _ hi)) hh

def root (hk : 0 < k) (z : ℂ) : ℂ := (IsAlgClosed.exists_pow_nat_eq z hk).choose

theorem root_pow (hk : 0 < k) (z : ℂ) : root hk z ^ k = z :=
  (IsAlgClosed.exists_pow_nat_eq z hk).choose_spec

theorem root_zero_limit (hk : 0 < k) : Tendsto (root hk) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (pow_pos he k)] with z hz
  rw [dist_zero_right]
  refine lt_of_pow_lt_pow_left₀ k he.le ?_
  rw [← norm_pow,root_pow]
  simpa using hz

def Passage.ramify {I : Type} {U : Ultrafilter I} {v : I → Space n} (hv : Tendsto v U (𝓝 0))
    (hk : 0 < k) : Passage U v 0 (0 : Space n) where
  π := powers k
  seq t i := root hk (v t i)
  tends := tendsto_pi_nhds.mpr (fun i => (root_zero_limit hk).comp (tendsto_pi_nhds.mp hv i))
  agrees := .of_forall fun _ => funext fun _ => root_pow _ _
  center := powers_zero hk.ne'
  regular := powers_regular _ _
  dom := powers_dom hk.ne'

end Ramify

/-!
## Compactness of the two coordinate charts of a blowup
-/

section Ratios

variable {I : Type} {U : Ultrafilter I} {f g : I → ℂ}

theorem bounded_limit {R : ℝ} (h : ∀ᶠ i in (U : Filter I), ‖f i‖ ≤ R) :
    ∃ z, Tendsto f U (𝓝 z) := by
  have hm : (Ultrafilter.map f U : Filter ℂ) ≤ 𝓟 (closedBall 0 R) := by
    rw [le_principal_iff]
    change ∀ᶠ i in (U : Filter I), dist (f i) 0 ≤ R
    simpa only [dist_zero_right] using h
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall 0 R).ultrafilter_le_nhds (Ultrafilter.map f U) hm
  exact ⟨z,hz⟩

theorem bounded_ratio (h : ∀ᶠ i in (U : Filter I), ‖g i‖ ≤ ‖f i‖) :
    ∃ z, Tendsto (fun i => g i/f i) U (𝓝 z) ∧ ∀ᶠ i in (U : Filter I), f i*(g i/f i) = g i := by
  have he : ∀ᶠ i in (U : Filter I), ‖g i/f i‖ ≤ 1 ∧ f i*(g i/f i) = g i := by
    filter_upwards [h] with i hi
    by_cases h₁ : f i = 0
    · have h₂ : g i = 0 := by simpa [h₁] using hi
      simp [h₁,h₂]
    · exact ⟨by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr h₁)).mpr hi,mul_div_cancel₀ _ h₁⟩
  obtain ⟨z,hz⟩ := bounded_limit (he.mono fun _ h => h.1)
  exact ⟨z,hz,he.mono fun _ h => h.2⟩

theorem ratio_cases (U : Ultrafilter I) (f g : I → ℂ) :
    (∃ (z : ℂ) (r : I → ℂ), Tendsto r U (𝓝 z) ∧ ∀ᶠ i in (U : Filter I), f i * r i = g i) ∨
      (∃ r : I → ℂ, Tendsto r U (𝓝 0) ∧ ∀ᶠ i in (U : Filter I), r i * g i = f i) := by
  rcases U.em (fun i => ‖g i‖ ≤ ‖f i‖) with h|h
  · obtain ⟨z,hz,he⟩ := bounded_ratio h
    exact .inl ⟨z,_,hz,he⟩
  obtain ⟨z,hz,he⟩ := bounded_ratio (h.mono fun _ h => le_of_not_ge h)
  by_cases h₀ : z = 0
  · subst z
    exact .inr ⟨_,hz,he.mono fun _ q => (mul_comm _ _).trans q⟩
  refine .inl ⟨z⁻¹,_,hz.inv₀ h₀,?_⟩
  filter_upwards [he,hz.eventually_ne h₀] with i hi hn
  calc
    f i * (f i/g i)⁻¹ = (g i*(f i/g i))*(f i/g i)⁻¹ := congrArg (· * (f i/g i)⁻¹) hi.symm
    _ = _ := by rw [mul_assoc,mul_inv_cancel₀ hn,mul_one]

end Ratios

/-!
## The two elementary blowup maps
-/

section Blowup

variable {n : ℕ}

def mix (i : Fin n) (p : Cyl n) : Cyl n :=
  (Function.update p.1 i (p.1 i*p.2),p.2)

theorem mix_zero (i : Fin n) : mix i (0,0) = (0,0) := by simp [mix]

theorem mix_regular (i : Fin n) (p : Cyl n) : Regular (mix i) p := by
  have hf k : Regular (fun z : Cyl n => z.1 k) p := ((axis_poly k).comp .fst).regular _
  have hg : Regular (fun z : Cyl n => z.2) p := PolyMap.snd.regular _
  refine Regular.pair (Regular.vector (fun k => ?_)) hg
  by_cases hk : k = i
  · subst k; simpa [mix] using (hf i).mul hg
  · simpa [mix,hk] using hf k

theorem mix_dom (i : Fin n) : Dominant (mix i) (0,0) := by
  have h : ¬ Null (Prod.snd : Cyl n → ℂ) (0,0) := by
    simpa using nonzero_vertical ((0,0) : Cyl n)
  apply Dominant.off analyticAt_snd h
  refine .of_forall fun z hz => ?_
  let g (t : Cyl n) := (Function.update t.1 i (t.1 i/t.2),t.2)
  have ht : (mix i z).2 ≠ 0 := hz
  have hg : ContinuousAt g (mix i z) := by
    unfold g
    fun_prop
  refine Full.of_inverse (a := g) ?_ ?_
  · have he : g (mix i z) = z := by simp [g,mix,hz]
    simpa [he] using hg.tendsto
  · filter_upwards [continuousAt_snd.eventually_ne ht] with t hne
    simp [mix,g,hne]

theorem mon_mix (a : Exp n) (i : Fin n) (z : Cyl n) :
    mon a (mix i z).1 = mon a z.1 * z.2 ^ a i := by
  let w j := if j = i then z.2 ^ a i else 1
  have he (j : Fin n) : ((mix i z).1 j)^a j = z.1 j^a j * w j := by
    by_cases h : j = i <;> simp [mix,w,h,mul_pow]
  unfold mon
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  simp [w]

variable {I : Type} {U : Ultrafilter I} {v : I → Cyl n}

theorem blowup_lifts (i : Fin n) (h : Tendsto v U (𝓝 (0,0))) :
    (∃ (b : ℂ) (A : Passage U v (0,0) ((0,b) : Cyl n)), A.π = scaling (axis i)) ∨
    (∃ A : Passage U v (0,0) ((0,0) : Cyl n), A.π = mix i) := by
  have hp : Tendsto (fun t => (v t).1) U (𝓝 0) := continuousAt_fst.tendsto.comp h
  have hq : Tendsto (fun t => (v t).2) U (𝓝 0) := continuousAt_snd.tendsto.comp h
  rcases ratio_cases U (fun t => (v t).1 i) (fun t => (v t).2) with ⟨b,r,hr,he⟩ | ⟨r,hr,he⟩
  · left
    have hh := (axis_poly i).regular 0
    refine ⟨b,⟨scaling (axis i),_,hp.prodMk_nhds hr,?_,by simp [scaling,axis],
      hh.scaleMap b,scale_dom hh (axis_nonzero i)⟩,rfl⟩
    exact he.mono fun _ h => Prod.ext rfl h
  · right
    have hv : Tendsto (fun t => Function.update (v t).1 i (r t)) U (𝓝 0) := by
      apply tendsto_pi_nhds.mpr
      intro j
      by_cases hj : j = i
      · subst j; simpa using hr
      · simpa [hj] using tendsto_pi_nhds.mp hp j
    refine ⟨⟨mix i,_,hv.prodMk_nhds hq,?_,mix_zero i,mix_regular i _,mix_dom i⟩,rfl⟩
    filter_upwards [he] with t ht
    simp [mix,ht]

end Blowup

end
end SharpPeriods.Alteration
