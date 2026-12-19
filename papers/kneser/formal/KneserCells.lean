import KneserBranch
import Short.TilingConverse

/-!
# Separation of the translated half-open cells

Transport the logarithm of the displacement along successive principal
logs without reducing its imaginary part modulo a full turn. It decreases
strictly. After the first step from the half-open tile the displacement
has negative real part, so the lifted angle is already below `-π/2`.
No later lift can represent a point of the same tile. This avoids a
Jordan separation argument for the nonreal cells.
-/

noncomputable section
open Set Complex Filter Function
open scoped Topology
namespace Short.Kneser.History
set_option autoImplicit false

def domain (L : ℂ) := tile L.re ∩ upper

def lifted (L z : ℂ) (n : ℕ) := chart L z - n*L - correction L (log^[n] z)

variable {L z w : ℂ} (pt : IsUpperFixed L)
include pt

lemma subregion : domain L ⊆ region L := fun _ h => ⟨pt.tile_subset h.1,h.2⟩

lemma lifted_succ (hz : z ∈ upper) (n : ℕ) :
    lifted L z (n+1) = lifted L z n + log (dslope log L (log^[n] z)) := by
  unfold lifted
  rw [iterate_succ_apply',correction_step pt (log_upper.iterate n hz),turn,Nat.cast_add,Nat.cast_one]
  ring

lemma lifted_anti (hz : z ∈ upper) : StrictAnti (fun n => (lifted L z n).im) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [lifted_succ pt hz,add_im,log_im]
  exact add_lt_of_neg_right _ (arg_neg_iff.mpr (slope_negative pt.pos (log_upper.iterate n hz)))

lemma lifted_exp (hz : z ∈ region L) (n : ℕ) : exp (lifted L z n) = log^[n] z - L := by
  rw [lifted,exp_sub,exp_sub,exp_chart hz.1.2.2.1,exp_nat_mul,pt.fixed,
    ← (koenigs_linearizes pt).iterate hz.2 n,mul_div_cancel_left₀ _ (pow_ne_zero _ (upper_ne pt.pos)),
    koenigs,mul_div_cancel_right₀ _ (exp_ne_zero _)]

lemma first_angle (hz : z ∈ region L) :
    -(3*Real.pi/2) < (lifted L z 1).im ∧ (lifted L z 1).im < 0 := by
  rw [lifted_succ pt hz.2 0]
  have h := displacement pt hz
  have hn := arg_neg_iff.mpr (slope_negative pt.pos hz.2)
  have hb := neg_pi_lt_arg (dslope log L z)
  simp only [add_im,lifted,chart,iterate_zero_apply,Nat.cast_zero,zero_mul,sub_zero,add_sub_cancel_right,
    log_im] at *
  constructor <;> linarith

lemma out_of_sector (hz : z ∈ domain L) {n : ℕ} (hn : 1 ≤ n) :
    (lifted L z n).im < -(Real.pi/2) := by
  refine ((lifted_anti pt hz.2).antitone hn).trans_lt ?_
  have hr : (log z).re < L.re := by
    rw [log_re,Real.log_lt_iff_lt_exp (norm_pos_iff.mpr (upper_ne hz.2))]
    exact hz.1.2
  have hi := (first_angle pt (subregion pt hz)).2
  by_contra! h
  have hh : 0 ≤ (exp (lifted L z 1)).re := by
    rw [exp_re]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨h,by linarith [Real.pi_pos]⟩)
  rw [lifted_exp pt (subregion pt hz),iterate_one,sub_re] at hh
  linarith

lemma no_return (hz : z ∈ domain L) (hw : w ∈ domain L) (n : ℕ)
    (he : chart L w = chart L z - n*L) : n = 0 ∧ z = w := by
  have hw' := subregion pt hw
  have eq : koenigs L w = koenigs L (log^[n] z) := by
    rw [← exp_chart hw'.1.2.2.1,he,exp_sub,exp_chart (subregion pt hz).1.2.2.1,
      exp_nat_mul,pt.fixed,← (koenigs_linearizes pt).iterate hz.2 n,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (upper_ne pt.pos))]
  have e := (koenigs_linearizes pt).injective pt hw.2 (log_upper.iterate n hz.2) eq
  have hn : n = 0 := by
    by_contra h
    have ht := out_of_sector pt hz (Nat.pos_of_ne_zero h)
    rw [lifted,← he,← e,chart,add_sub_cancel_right] at ht
    exact ht.not_ge (displacement pt hw').1
  simpa only [hn,iterate_zero_apply] using And.intro hn e.symm

lemma chart_injective {j k : ℤ} (hz : z ∈ domain L) (hw : w ∈ domain L)
    (he : chart L z + j*L = chart L w + k*L) : z = w ∧ j = k := by
  wlog h : j ≤ k generalizing z w j k
  · obtain ⟨e,f⟩ := this hw hz he.symm (le_of_not_ge h)
    exact ⟨e.symm,f.symm⟩
  let n := (k-j).toNat
  have hn : (n:ℤ) = k-j := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  have he' : chart L w = chart L z - n*L := by
    rw [show (n:ℂ) = (k:ℂ)-j by exact_mod_cast hn]
    linear_combination -he
  obtain ⟨e,f⟩ := no_return pt hz hw n he'
  exact ⟨f,by omega⟩

lemma exp_upper (hz : z ∈ region L) : exp z ∈ upper := by
  change 0 < (exp z).im
  rw [exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.2 ((pt.im_upper hz.1).trans pt.lt_pi))

lemma edge (hz : z ∈ domain L) (he : z.re = L.re) : chart L (exp z) = chart L z + L := by
  have hw : exp z ∈ region L := ⟨pt.exp_seam hz.1 he,exp_upper pt (subregion pt hz)⟩
  have hlog : log (exp z) = z := log_exp
    ((neg_neg_of_pos Real.pi_pos).trans hz.2) ((pt.im_upper (subregion pt hz).1).trans pt.lt_pi).le
  let t := lifted L (exp z) 1
  let u := log (z-L)
  have h : exp t = exp u := by
    unfold t u
    rw [lifted_exp pt hw,iterate_one,hlog,exp_log (sub_ne_zero.mpr (subregion pt hz).1.2.2.1)]
  let r := (↑(Real.pi/2) : ℂ)*I
  have hri : r.im = Real.pi/2 := by simp [r]
  have ht : -(3*Real.pi/2) < t.im ∧ t.im < 0 := first_angle pt hw
  have hu : -(Real.pi/2) ≤ u.im ∧ u.im < 0 := displacement pt (subregion pt hz)
  have ee : t+r = u+r := by
    apply exp_inj_of_neg_pi_lt_of_le_pi <;>
      first | (rw [add_im,hri]; linarith [Real.pi_pos]) | rw [exp_add,exp_add,h]
  have e := add_right_cancel ee
  simp only [t,lifted,Nat.cast_one,one_mul,iterate_one,hlog,u] at e
  unfold chart at *
  linear_combination e

lemma edge_germ (hz : z ∈ domain L) (he : z.re = L.re) :
    ∀ᶠ w in 𝓝 z, chart L (exp w) = chart L w + L := by
  have hr := subregion pt hz
  have hx : exp z ∈ region L := ⟨pt.exp_seam hz.1 he,exp_upper pt hr⟩
  have h := (chart_branch pt (koenigs_linearizes pt)).analytic
  let f (w : ℂ) := chart L (exp w) - (chart L w + L)
  have hc : ContinuousAt f z :=
    ((h _ hx).continuousAt.comp continuous_exp.continuousAt).sub ((h _ hr).continuousAt.add continuousAt_const)
  have h0 : f z = 0 := sub_eq_zero.mpr (edge pt hz he)
  have hs : ∀ᶠ w in 𝓝 z, |(f w).im| < Real.pi :=
    (continuous_im.continuousAt.comp hc).abs.eventually_lt continuousAt_const (by simp [h0,Real.pi_pos])
  filter_upwards [hs,open_upper.mem_nhds hz.2,continuous_exp.continuousAt.preimage_mem_nhds
    (open_upper.mem_nhds hx.2),eventually_ne_nhds hr.1.2.2.1,
    continuous_exp.continuousAt.eventually_ne hx.1.2.2.1,
    continuous_im.continuousAt.eventually_lt continuousAt_const ((pt.im_upper hr.1).trans pt.lt_pi)]
    with w hsm hw hex hne he' him
  have hlog : log (exp w) = w := log_exp ((neg_neg_of_pos Real.pi_pos).trans hw) him.le
  have ee := (koenigs_linearizes pt).equation _ hex
  rw [hlog] at ee
  have e : exp (f w) = exp 0 := by
    unfold f
    rw [exp_zero,← exp_eq_exp_iff_exp_sub_eq_one,exp_add,exp_chart he',exp_chart hne,pt.fixed,mul_comm,ee]
  exact sub_eq_zero.mp (exp_inj_of_neg_pi_lt_of_le_pi (abs_lt.mp hsm).1 (abs_lt.mp hsm).2.le
    (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]) e)

end Short.Kneser.History
