import KneserCells

/-!
# Excluding the real sides from the interior

A real side lifts via two or three logarithms to height π. The
logarithm of the displacement there is taken below the principal
strip. At strictly greater heights such a lift belongs to no cell,
even if translates of the whole height-π line are adjoined.
-/

noncomputable section
open Set Complex Function Filter
open scoped Topology
namespace Short.Kneser.History
set_option autoImplicit false

def high (L z : ℂ) := log (-(z-L)) - Real.pi * I + correction L z

def row (L : ℂ) : Set ℂ := {w | ∃ z : ℂ, z.im = Real.pi ∧ ∃ k : ℤ, high L z + k*L = w}

variable {L z w : ℂ} (pt : IsUpperFixed L)

lemma exp_high (hz : z ≠ L) : exp (high L z) = koenigs L z := by
  rw [high,exp_add,exp_sub,exp_log (neg_ne_zero.mpr (sub_ne_zero.mpr hz)),
    exp_pi_mul_I,koenigs]
  ring

lemma high_angle (hz : L.im < z.im) : (high L z - correction L z).im < -Real.pi := by
  have h := arg_neg_iff.mpr (show (-(z-L)).im < 0 by simpa using hz)
  simp only [high,add_sub_cancel_right,sub_im,log_im,mul_I_im,ofReal_re]
  linarith

include pt in
lemma high_analytic (hz : L.im < z.im) : AnalyticAt ℂ (high L) z := by
  have h : -(z-L) ∈ slitPlane :=
    mem_slitPlane_iff.mpr (.inr (show (-(z-L)).im < 0 by simpa using hz).ne)
  exact (((analyticAt_id.sub analyticAt_const).neg.clog h).sub analyticAt_const).add
    ((correction_data pt).2 z (pt.pos.trans hz))

lemma small_iterate (hz : z ∈ upper) (n : ℕ) : (log^[n+1] z).im < Real.pi := by
  rw [iterate_succ_apply',log_im,arg_lt_pi_iff]
  exact .inr (show 0 < (log^[n] z).im from log_upper.iterate n hz).ne'

include pt

private lemma transport {u v : ℂ} (hz : z ∈ upper) (hw : w ∈ upper)
    (hu : exp u = koenigs L z) (hv : exp v = koenigs L w) (n : ℕ)
    (he : v = u - n*L) : w = log^[n] z ∧
      (v - correction L w).im ≤ (u - correction L z).im := by
  have eq : koenigs L w = koenigs L (log^[n] z) := by
    rw [← hv,he,exp_sub,hu,exp_nat_mul,pt.fixed,← (koenigs_linearizes pt).iterate hz n,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (upper_ne pt.pos))]
  have e := (koenigs_linearizes pt).injective pt hw (log_upper.iterate n hz) eq
  have hh := (lifted_anti pt hz).antitone (Nat.zero_le n)
  simp only [lifted,iterate_zero_apply,Nat.cast_zero,zero_mul,sub_zero,sub_im] at hh
  exact ⟨e,by rw [he,e,sub_im,sub_im,sub_im]; linarith⟩

private lemma separate (hz : Real.pi < z.im) {u : ℂ} (hw : w ∈ upper) (hu : exp u = koenigs L w)
    (hb : w.im ≤ Real.pi) (he : w.im = Real.pi ∨ -Real.pi ≤ (u - correction L w).im)
    (j k : ℤ) : high L z + j*L ≠ u + k*L := by
  intro e
  have ht : z ∈ upper := Real.pi_pos.trans hz
  have h : exp (high L z) = koenigs L z :=
    exp_high (fun h => (pt.lt_pi.trans hz).ne' (congrArg im h))
  rcases le_total j k with hj | hk
  · let n := (k-j).toNat
    have hn : (n:ℤ) = k-j := Int.toNat_of_nonneg (sub_nonneg.mpr hj)
    have hh : u = high L z - n*L := by
      rw [show (n:ℂ) = (k:ℂ)-j by exact_mod_cast hn]
      linear_combination -e
    obtain ⟨hw',hb'⟩ := transport pt ht hw h hu n hh
    rcases he with he | he
    · rw [hw'] at he
      generalize n = m at he
      cases m with
      | zero => exact hz.ne' he
      | succ n => exact (small_iterate ht n).ne he
    exact (hb'.trans_lt (high_angle (pt.lt_pi.trans hz))).not_ge he
  let n := (j-k).toNat
  have hn : (n:ℤ) = j-k := Int.toNat_of_nonneg (sub_nonneg.mpr hk)
  have hh : high L z = u - n*L := by
    rw [show (n:ℂ) = (j:ℂ)-k by exact_mod_cast hn]
    linear_combination e
  rw [(transport pt hw ht hu h n hh).1] at hz
  generalize n = m at hz
  cases m with
  | zero => exact hz.not_ge hb
  | succ n => exact hz.not_ge (small_iterate hw n).le

lemma outside (hz : Real.pi < z.im) (k : ℤ) :
    high L z + k*L ∉ cells L (chart L) ∪ row L := by
  rintro (⟨w,hw,j,e⟩ | ⟨w,hw,j,e⟩)
  · have hi := displacement pt hw
    have hh : -Real.pi ≤ (chart L w - correction L w).im := by
      rw [chart,add_sub_cancel_right]
      linarith [Real.pi_pos]
    exact separate pt hz hw.2 (exp_chart hw.1.2.2.1) ((pt.im_upper hw.1).trans pt.lt_pi).le
      (.inr hh) k j e.symm
  have hn : w ≠ L := fun e => pt.lt_pi.ne (e ▸ hw)
  exact separate pt hz (show 0 < w.im by rw [hw]; exact Real.pi_pos)
    (exp_high hn) hw.le (.inl hw) k j e.symm

lemma row_not_interior (hz : z ∈ row L) : z ∉ interior (cells L (chart L) ∪ row L) := by
  obtain ⟨w,hw,k,rfl⟩ := hz
  let p := fun t : ℝ => w + (t:ℂ)*I
  have hp : p 0 = w := by simp [p]
  have hc : ContinuousAt (fun t : ℝ => high L (p t) + k*L) 0 := by
    have hh : AnalyticAt ℂ (high L) (p 0) := high_analytic pt (by rw [hp,hw]; exact pt.lt_pi)
    exact (hh.continuousAt.comp (by unfold p; fun_prop)).add continuousAt_const
  intro h
  rw [← hp] at h
  have hh := hc.eventually (mem_interior_iff_mem_nhds.mp h)
  obtain ⟨t,ht,he⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact outside pt (show Real.pi < (p t).im by simpa [p,hw] using ht) k he

end Short.Kneser.History
