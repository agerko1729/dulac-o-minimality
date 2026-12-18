module

public import LeadingQuestion
public import Speissegger.Logarithm.Image

@[expose] public section
noncomputable section
open Set Filter Topology Metric Speissegger.Question
namespace Speissegger.Paper
set_option autoImplicit false

theorem leading_log : LeadingLog := by
  intro G C a c hC ha hc hG hlim
  let B (z : ℂ) := G z * Complex.exp ((a:ℂ)*z)
  change Tendsto B (towards C) (𝓝 (c:ℂ)) at hlim
  have hz : (c:ℂ) ∈ Complex.slitPlane := Or.inl hc
  let K := ‖Complex.log (c:ℂ)‖+1
  have hk : 0 < K := by dsimp [K]; positivity
  have ht := ((analyticAt_clog hz).continuousAt.norm).tendsto.comp hlim
  have hh : ∀ᶠ z in towards C, B z ∈ Complex.slitPlane ∧ ‖Complex.log (B z)‖ ≤ K := by
    filter_upwards [hlim.eventually (Complex.isOpen_slitPlane.eventually_mem hz),
      ht.eventually (gt_mem_nhds (lt_add_one _))] with z h₁ h₂
    exact ⟨h₁,h₂.le⟩
  obtain ⟨R,hR⟩ := towards_test.mp hh
  obtain ⟨D,hd,hr,hi⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop R).and (quadratic_nested C hC))).exists
  have hd' := zero_lt_one.trans_le hd
  have hB (z : ℂ) (hz : z ∈ quadratic D) := hR z (hi hz) (hr.trans (quadratic_depth hd hz).1)
  let L (z : ℂ) := (a:ℂ)*z - Complex.log (B z)
  have hm : DifferentiableOn ℂ (fun z => (a:ℂ)*z) (quadratic D) := by fun_prop
  have hl : DifferentiableOn ℂ L (quadratic D) :=
    hm.sub (((hG.mono hi).mul hm.cexp).clog (fun z hz => (hB z hz).1))
  have hb (z : ℂ) (hz : z ∈ quadratic D) : ‖L z - (a:ℂ)*z‖ ≤ K := by
    dsimp only [L]
    rw [sub_sub_cancel_left,norm_neg]
    exact (hB z hz).2
  refine ⟨D,hd',hi,L,hl,?_,?_,?_,?_⟩
  · intro z hz
    dsimp only [L]
    rw [neg_sub,sub_eq_add_neg,Complex.exp_add,
      Complex.exp_log (Complex.slitPlane_ne_zero (hB z hz).1)]
    dsimp only [B]
    rw [mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]
  · intro x y hx hy
    have he : B x = (↑(y * Real.exp (a*x)) : ℂ) := by
      simp only [B,hy,Complex.ofReal_mul,Complex.ofReal_exp]
    have hp := (hB x hx).1
    rw [he] at hp
    have hpos : 0 < y * Real.exp (a*x) := by
      rcases hp with hh|hh
      · exact hh
      · exact (hh rfl).elim
    have hy' : 0 < y := (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp hpos
    refine ⟨hy',?_⟩
    dsimp only [L]
    rw [he,← Complex.ofReal_log hpos.le,Real.log_mul hy'.ne' (Real.exp_ne_zero _),
       Real.log_exp,Complex.ofReal_add,Complex.ofReal_mul]
    ring
  · obtain ⟨E,he,hE⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (quadratic_disks D hd' (inv_pos.mpr ha) (K := 3*K/a) (by positivity))).exists
    refine ⟨E,he,?_⟩
    intro w hw
    have hsub := hE w hw
    obtain ⟨z,hz,eq⟩ := covers_centre ha hk (hl.mono hsub) fun z hz => hb z (hsub hz)
    refine ⟨z,hsub hz,?_⟩
    rw [eq,← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ ha.ne',Complex.ofReal_one,one_mul]
  · intro E he
    obtain ⟨F,hf,hfd,hfe⟩ := ((eventually_gt_atTop (0:ℝ)).and
      ((quadratic_nested D hd').and (quadratic_disks E he ha hk.le))).exists
    refine ⟨F,hf,fun z hz => ⟨hfd hz,hfe z hz ?_⟩⟩
    simpa only [mem_closedBall,dist_eq_norm] using hb z (hfd hz)

end Speissegger.Paper
