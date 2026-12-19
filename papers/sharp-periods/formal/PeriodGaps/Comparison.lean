module

public import PeriodGaps.Projection

@[expose] public section

/-!
# Every bounded nonzero gap is comparable to one of the ordered monomials
-/

namespace SharpPeriods.Alteration.Gaps

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Two comparable terms in a vanishing sum
-/

section gSimilar

variable {A B : ℝ} {x y z : ℂ}

def Similar (A : ℝ) (x y : ℂ) := ‖x‖ ≤ A * ‖y‖ ∧ ‖y‖ ≤ A * ‖x‖

theorem Similar.symm (h : Similar A x y) : Similar A y x := ⟨h.2,h.1⟩

theorem Similar.mono (h : Similar A x y) (he : A ≤ B) : Similar B x y :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)),
   h.2.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

theorem Similar.trans (h : Similar A x y) (g : Similar B y z) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Similar (A*B) x z := by
  constructor
  · rw [mul_assoc]; exact h.1.trans (mul_le_mul_of_nonneg_left g.1 ha)
  rw [mul_comm A,mul_assoc]; exact g.2.trans (mul_le_mul_of_nonneg_left h.2 hb)

theorem Similar.mul (h : Similar A x y) (z : ℂ) : Similar A (x*z) (y*z) := by
  simp only [Similar,norm_mul,← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right h.1 (norm_nonneg _),mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)⟩

theorem Similar.cancel (h : Similar A (x*z) (y*z)) (hz : z ≠ 0) : Similar A x y := by
  simp only [Similar,norm_mul,← mul_assoc] at h
  exact ⟨le_of_mul_le_mul_right h.1 (norm_pos_iff.mpr hz),le_of_mul_le_mul_right h.2 (norm_pos_iff.mpr hz)⟩

theorem root_bound {n : ℕ} (h : ‖x^n‖ ≤ A * ‖y^n‖) (hA : 1 ≤ A) (hn : 0 < n) : ‖x‖ ≤ A * ‖y‖ := by
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [mul_pow,← norm_pow,← norm_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hA hn.ne') (norm_nonneg _))

theorem Similar.root {n : ℕ} (h : Similar A (x^n) (y^n)) (hA : 1 ≤ A) (hn : 0 < n) : Similar A x y :=
  ⟨root_bound h.1 hA hn,root_bound h.2 hA hn⟩

/-- Two nonzero terms of a vanishing sum have comparable modulus. -/
theorem similar_pair {n : ℕ} {f : Fin n → ℂ} (ht : ∑ i, f i = 0) (hp : ∃ i, f i ≠ 0) :
    ∃ i j, i < j ∧ f i ≠ 0 ∧ f j ≠ 0 ∧ Similar n (f i) (f j) := by
  classical
  obtain ⟨k,hk⟩ := hp
  obtain ⟨i,hi,h⟩ := Finset.exists_max_image Finset.univ (fun i => ‖f i‖) ⟨k,Finset.mem_univ _⟩
  have ha : 0 < ‖f i‖ := (norm_pos_iff.mpr hk).trans_le (h k (Finset.mem_univ _))
  let s := Finset.univ.erase i
  have he : ∑ j ∈ s, f j = -f i := eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add _ _ hi).trans ht)
  have hs : s.Nonempty := by
    by_contra! hu
    rw [hu,Finset.sum_empty] at he
    exact norm_pos_iff.mp ha (neg_eq_zero.mp he.symm)
  obtain ⟨j,hj,h'⟩ := Finset.exists_max_image s (fun j => ‖f j‖) hs
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from k.pos)
  have he' : ‖f i‖ ≤ n * ‖f j‖ := by
    have hcard : (s.card:ℝ) ≤ n := Nat.cast_le.mpr (by simp [s])
    rw [← norm_neg,← he]
    exact (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h').trans
      (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (norm_nonneg _)))
  have hb : f j ≠ 0 := by rintro hg; rw [hg,norm_zero,mul_zero] at he'; exact ha.not_ge he'
  have hu : Similar n (f i) (f j) :=
    ⟨he',(h j (Finset.mem_univ _)).trans (le_mul_of_one_le_left (norm_nonneg _) hn)⟩
  rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with h₁|h₁
  · exact ⟨j,i,h₁,hb,norm_pos_iff.mp ha,hu.symm⟩
  exact ⟨i,j,h₁,norm_pos_iff.mp ha,hb,hu⟩

end gSimilar

/-!
## Local comparison of coefficients with their monomials
-/

section gNorms

open Circuit Probe

variable {m n d D k : ℕ} {P : Source n d D} {E : Equation P} {o : Space m} {β : Space m → Space n}

theorem units {f : Space m → ℂ} (hf : ContinuousAt f 0) (hu : f 0 ≠ 0) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ x in 𝓝 0, Similar C (f x) 1 := by
  filter_upwards [eventually_gt_atTop ‖f 0‖,eventually_gt_atTop (‖f 0‖⁻¹)] with C hc hd
  have hp : 1 < C*‖f 0‖ := (div_lt_iff₀ (norm_pos_iff.mpr hu)).mp (by simpa using hd)
  filter_upwards [hf.norm.eventually_lt continuousAt_const hc,
    continuousAt_const.eventually_lt (continuousAt_const.mul hf.norm) hp] with x hx hy
  simpa [Similar] using And.intro hx.le hy.le

theorem add_diff {a b : Exp m} (h : a ≤ b) : a+(b-a) = b :=
  funext fun v => Nat.add_sub_of_le (h v)

theorem mon_le (x : Space m) (hx : ∀ i, ‖x i‖ ≤ 1) (a : Exp m) : ‖mon a x‖ ≤ 1 := by
  unfold mon
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx i))

theorem mon_anti {x : Space m} (hx : ∀ i, ‖x i‖ ≤ 1) {a b : Exp m} (h : a ≤ b) :
    ‖mon b x‖ ≤ ‖mon a x‖ := by
  rw [← add_diff h,mon_add,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (mon_le x hx _)

theorem near_small : ∀ᶠ x : Space m in 𝓝 0, ∀ i, ‖x i‖ ≤ 1 :=
  eventually_all.mpr fun i => ((continuous_apply i).continuousAt.norm.eventually_lt
    continuousAt_const (by simp)).mono fun _ h => h.le

namespace Data

variable (T : Data E β o k)

theorem similar (i : E.Active) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ x in 𝓝 0,
      Similar C (pol (E.c i.val) (β (ram o (multiplier d) x))) (mon (T.high i) x) := by
  filter_upwards [units (T.term i).regular.analytic.continuousAt (T.term i).nonzero] with C hc
  filter_upwards [(ram_tends (b := o) (mult_pos d)).eventually (hc.and (T.term i).eqn)] with x hx
  rw [hx.2,(T.fits i).ram]
  change Similar C (mon (T.high i) x * _) _
  rw [mul_comm]
  simpa only [one_mul] using hx.1.mul (mon (T.high i) x)

theorem all_similar :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ x in 𝓝 0, ∀ i : E.Active,
      Similar C (pol (E.c i.val) (β (ram o (multiplier d) x))) (mon (T.high i) x) := by
  obtain ⟨C,hC,h⟩ := ((eventually_ge_atTop (1:ℝ)).and (eventually_all.mpr T.similar)).exists
  exact ⟨C,hC,eventually_all.mpr h⟩

theorem span_zero : 0 ∈ T.span := by
  let i : E.Active := ⟨Fin.last _,by simp [E.lead]⟩
  exact T.mem_span.mpr ⟨i,i,le_rfl,funext fun _ => by simp [gap]⟩

end Data

end gNorms

/-!
## Every bounded nonzero gap is comparable to one of the ordered monomials
-/

section gApprox

open Circuit Probe

namespace Data

variable {m n d D k : ℕ} {P : Source n d D} {E : Equation P} {o : Space m} {β : Space m → Space n}
  (T : Data E β o k) {x : Space m} {z : ℂ} {C : ℝ}

theorem estimate (hx : ∀ v, ‖x v‖ ≤ 1) (hC : 1 ≤ C) (hz : z ≠ 0)
    (i j : E.Active) (hij : i.val < j.val) (hj : mon (T.high j) x ≠ 0)
    (h : Similar C (mon (T.high i) x * z^i.val.val) (mon (T.high j) x * z^j.val.val)) :
    1 ≤ C*‖z‖ ∨ ∃ e ∈ T.span, Similar C z (mon e x) := by
  let w := step i.val j.val
  have hw : 0 < w := step_pos ..
  have hh : Similar C (mon (T.high i) x) (mon (T.high j) x * z^w) := by
    apply Similar.cancel _ (pow_ne_zero i.val.val hz)
    rw [← step_eq hij,pow_add] at h
    rw [mul_assoc,mul_comm (z^w)]
    exact h
  rcases T.ordered i j with he|he
  · left
    have hv : ‖mon (T.high j) x‖ ≤ ‖mon (T.high i) x‖ :=
      mon_anti hx (fun v => Nat.mul_le_mul_right _ (he v))
    have hv' : ‖(1:ℂ)^w‖ ≤ C*‖z^w‖ := by
      apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hj)
      simpa [norm_mul,mul_comm,mul_left_comm,mul_assoc] using hv.trans hh.1
    simpa using root_bound hv' hC hw
  right
  refine ⟨T.gap i j,T.mem_span.mpr ⟨i,j,he,rfl⟩,?_⟩
  rw [← T.gap_eq i j he,mon_add,mon_pow] at hh
  apply Similar.root _ hC hw
  apply Similar.cancel _ hj
  simpa only [mul_comm] using hh.symm

theorem approx (b : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ x in 𝓝 0, ∀ y z,
    P.roots (β (ram o (multiplier d) x)) y → P.roots (β (ram o (multiplier d) x)) z →
    y ≠ z → ‖y-z‖ ≤ b → ∃ e ∈ T.span, Similar C (y-z) (mon e x) := by
  obtain ⟨A,hA,ha⟩ := T.all_similar
  let N : ℝ := (d^2+1 : ℕ)
  have hN : 1 ≤ N := by unfold N; exact_mod_cast (show 1 ≤ d^2+1 by omega)
  let C := (A*N)*A
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hN) hA
  refine ⟨max C b,hC.trans (le_max_left ..),?_⟩
  filter_upwards [near_small,ha] with x hx ha y z hy hz hn hb
  let u := β (ram o (multiplier d) x)
  let f i := pol (E.c i) u * (y-z)^i.val
  have hf : f (Fin.last _) ≠ 0 := by simp [f,pol,E.lead,sub_ne_zero.mpr hn]
  obtain ⟨i,j,hij,hi,hj,hr⟩ := similar_pair (f := f) (E.eqn u y z hy hz) ⟨_,hf⟩
  let p : E.Active := ⟨i,by intro he; simp [f,pol,he] at hi⟩
  let q : E.Active := ⟨j,by intro he; simp [f,pol,he] at hj⟩
  have hh := ((ha p).symm.mul ((y-z)^i.val)).trans hr (by positivity) (by positivity)
  have he := hh.trans ((ha q).mul ((y-z)^j.val)) (by positivity) (by positivity)
  have hq : mon (T.high q) x ≠ 0 := by
    intro h
    have hc := (ha q).1
    rw [h,norm_zero,mul_zero,norm_le_zero_iff] at hc
    exact hj (by unfold f; rw [show pol (E.c j) u = 0 from hc,zero_mul])
  rcases T.estimate hx hC (sub_ne_zero.mpr hn) p q hij hq he with h|⟨e,he,hu⟩
  · refine ⟨0,T.span_zero,?_⟩
    simp only [Similar,mon_zero,norm_one,mul_one]
    exact ⟨hb.trans (le_max_right ..),h.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))⟩
  exact ⟨e,he,hu.mono (le_max_left ..)⟩

end Data

end gApprox

end
end SharpPeriods.Alteration.Gaps
