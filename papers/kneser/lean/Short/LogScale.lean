import Short.Flat
import AbelFormalization.ExpLogDomain
import Mathlib.Analysis.Real.Hyperreal

/-!
The order on the hyperreals simultaneously decides all comparisons of
finite logarithmic depths. If two divergent scales are within a finite
power of each other, three further logarithms have difference tending
to zero along a strictly increasing subsequence.
-/

noncomputable section
open AbelFormalization Filter Function
namespace Short
set_option autoImplicit false

def LogScale (s : ℕ → ℝ) (d : ℕ) : Hyperreal :=
  Hyperreal.ofSeq (fun n ↦ L^[d] (s n))

theorem lt_LogScale {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (d : ℕ) (x : ℝ) :
    (x : Hyperreal) < LogScale s d :=
  Hyperreal.ofSeq_lt_ofSeq.mpr
    ((((tendsto_L_iterate_atTop d).comp hs).eventually (eventually_gt_atTop x)).filter_mono
      Nat.hyperfilter_le_atTop)

theorem LogScale_pos {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (d : ℕ) :
    0 < LogScale s d := lt_LogScale hs d 0

theorem LogScale_succ_le {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (d : ℕ) :
    LogScale s (d+1) ≤ LogScale s d := by
  apply Hyperreal.ofSeq_le_ofSeq.mpr
  apply Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [((tendsto_L_iterate_atTop d).comp hs).eventually
    (eventually_gt_atTop (0 : ℝ))] with n hn
  rw [iterate_succ_apply']
  exact (Real.log_le_sub_one_of_pos hn).trans (sub_le_self _ zero_le_one)

theorem LogScale_pow (s : ℕ → ℝ) (d k : ℕ) :
    LogScale s d ^ k = Hyperreal.ofSeq (fun n ↦ (L^[d] (s n))^k) :=
  (map_pow (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)) (fun n ↦ L^[d] (s n)) k).symm

theorem negl_inv_iff {x y : Hyperreal} (hy : 0 < y) :
    Flat.Negl x y⁻¹ ↔ ∀ k : ℕ, x^k ≤ y := by
  simp only [Flat.Negl, abs_of_pos (inv_pos.mpr hy), inv_mul_le_iff₀ hy, mul_one]

theorem LogScale_succ_negl {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (d : ℕ) :
    Flat.Negl (LogScale s (d+1)) (LogScale s d)⁻¹ := by
  apply (negl_inv_iff (LogScale_pos hs d)).mpr
  intro k
  rw [LogScale_pow]
  apply Hyperreal.ofSeq_le_ofSeq.mpr
  apply Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop
  have hx := (tendsto_L_iterate_atTop d).comp hs
  have h := (Real.isLittleO_pow_log_id_atTop (n := k)).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hx.eventually h, hx.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hp
  change ‖Real.log (L^[d] (s n)) ^ k‖ ≤ 1 * ‖L^[d] (s n)‖ at hn
  change 0 < L^[d] (s n) at hp
  simp only [one_mul, Real.norm_eq_abs, abs_of_pos hp] at hn
  rw [iterate_succ_apply']
  exact (le_abs_self _).trans hn

/-- A fixed power bound becomes a bounded additive error after two logs. -/
theorem triple_log_bound {x y : ℝ} {k : ℕ} (hk : 0 < k) (hx : Real.exp 1 < x)
    (hl : x ≤ y) (hu : y ≤ x^k) :
    0 ≤ L^[3] y - L^[3] x ∧
      L^[3] y - L^[3] x ≤ Real.log (L^[2] x + Real.log k) - Real.log (L^[2] x) := by
  have h₀ : 0 < x := (Real.exp_pos 1).trans hx
  have h₁ : 1 < Real.log x := (Real.lt_log_iff_exp_lt h₀).mpr hx
  have h₁' : 0 < Real.log x := zero_lt_one.trans h₁
  have h₂ : 0 < Real.log (Real.log x) := Real.log_pos h₁
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hl₁ := Real.log_le_log h₀ hl
  have hl₂ := Real.log_le_log h₁' hl₁
  have hu₁ : Real.log y ≤ (k : ℝ) * Real.log x := by
    simpa only [Real.log_pow] using Real.log_le_log (h₀.trans_le hl) hu
  have hu₂ : Real.log (Real.log y) ≤ Real.log (Real.log x) + Real.log k := by
    rw [add_comm, ← Real.log_mul (ne_of_gt hk') (ne_of_gt h₁')]
    exact Real.log_le_log (h₁'.trans_le hl₁) hu₁
  exact ⟨sub_nonneg.mpr (Real.log_le_log h₂ hl₂),
    sub_le_sub_right (Real.log_le_log (h₂.trans_le hl₂) hu₂) _⟩

theorem triple_log_limit {s t : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {k : ℕ} (hk : 0 < k) (hb : ∀ n, s n ≤ t n ∧ t n ≤ (s n)^k) :
    Tendsto (fun n ↦ L^[3] (t n) - L^[3] (s n)) atTop (nhds 0) := by
  have h := (hs.eventually (eventually_gt_atTop (Real.exp 1))).mono fun n hn ↦
    triple_log_bound hk hn (hb n).1 (hb n).2
  exact squeeze_zero' (h.mono fun _ h ↦ h.1) (h.mono fun _ h ↦ h.2)
    ((Real.tendsto_log_comp_add_sub_log (Real.log k)).comp ((tendsto_L_iterate_atTop 2).comp hs))

theorem subseq_of_hyper {p : ℕ → Prop} (h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), p n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, p (φ n) := by
  apply Nat.exists_strictMono_subsequence
  intro N
  exact (((eventually_gt_atTop N).filter_mono Nat.hyperfilter_le_atTop).and h).exists

/-- Failure of the power gap forces a logarithmic collision. -/
theorem LogScale_collision {s t : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (ht : Tendsto t atTop atTop) (d e : ℕ) (hle : LogScale s d ≤ LogScale t e)
    (hbad : ¬ Flat.Negl (LogScale s d) (LogScale t e)⁻¹) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ L^[3+e] (t (φ n)) - L^[3+d] (s (φ n))) atTop (nhds 0) := by
  rw [negl_inv_iff (LogScale_pos ht e)] at hbad
  push Not at hbad
  obtain ⟨k, hk⟩ := hbad
  have hk' : 0 < k := by
    by_contra hn
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hk
    exact (lt_LogScale ht e 1).not_gt hk
  rw [LogScale_pow] at hk
  have hlo := Hyperreal.ofSeq_le_ofSeq.mp hle
  have hup := Hyperreal.ofSeq_le_ofSeq.mp hk.le
  obtain ⟨φ, hφ, hp⟩ := subseq_of_hyper (hlo.and hup)
  refine ⟨φ, hφ, ?_⟩
  have h := triple_log_limit
    (s := fun n ↦ L^[d] (s (φ n))) (t := fun n ↦ L^[e] (t (φ n)))
    (((tendsto_L_iterate_atTop d).comp hs).comp hφ.tendsto_atTop) hk' hp
  simpa only [iterate_add_apply] using h

end Short
