module

public import DulacOmin.IndexSecant

@[expose] public section

/-!
# Comparing the signs of two winding numbers

Here is an alternative to the turning number theorem used in the
index argument of *A common o-minimal structure for Dulac maps and first
returns*. Suppose locally the curve increases in some
linear coordinate in which the field is positive. The field then
has the same winding number as a short forward chord. Fix an
off-curve point and choose a nearest curve point. The vectors to
these two points from any other curve point have positive dot
product. This bounds
the difference between twice the winding around the off-curve
point and the field winding by strictly less than three.
The two integers cannot have opposite signs.
-/

noncomputable section
open Set Function Filter Topology Dulac

namespace DulacOmin.Index

def OrderedAt (V : Plane → Plane) (f : ℝ → Plane) (t : ℝ) : Prop :=
  ∃ l : Plane →L[ℝ] ℝ, 0 < l (V (f t)) ∧ ∃ U ∈ 𝓝 t, StrictMonoOn (l ∘ f) U

structure Compatible (V : Plane → Plane) (f : ℝ → Plane) : Prop extends Simple f where
  ordered : ∀ t ∈ Icc 0 1, OrderedAt V f t

private theorem projection {l : Plane →L[ℝ] ℝ} {z : Plane} (h : 0 < l z) :
    0 < l (vec.symm (dir (vec z))) := by
  have hn : vec z ≠ 0 := fun he => h.ne' (by
    rw [show z = 0 from vec.injective (he.trans (map_zero vec).symm),map_zero])
  have he : dir (vec z) = ‖vec z‖⁻¹ • vec z := by
    simp [dir,Complex.real_smul,div_eq_mul_inv,mul_comm]
  rw [he,map_smul,vec.symm_apply_apply,map_smul]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) h

theorem no_opposite {l : Plane →L[ℝ] ℝ} {x y : Plane} (hx : 0 < l x) (hy : 0 < l y) :
    dir (vec x) ≠ -dir (vec y) := by
  intro he
  have h := projection hx
  rw [he,map_neg,map_neg] at h
  exact (neg_pos.mp h).not_gt (projection hy)

variable {V : Plane → Plane} {f : ℝ → Plane} {F : Plane → ℝ} {c : ℝ}

theorem Compatible.field (h : Compatible V f) (hv : Continuous V) :
    Loop (fun t => vec (V (f t))) := by
  refine ⟨vec.continuous.comp (hv.comp h.cont), fun t => congrArg (vec ∘ V) (h.per t), ?_⟩
  intro t he
  obtain ⟨y,hy,he'⟩ := h.per.exists_mem_Ico₀ zero_lt_one t
  obtain ⟨l,hl,_⟩ := h.ordered y (Ico_subset_Icc_self hy)
  rw [← he', show V (f t) = 0 from vec.injective (he.trans (map_zero vec).symm),map_zero] at hl
  exact lt_irrefl _ hl

theorem Compatible.step (h : Compatible V f) (hv : Continuous V) :
    ∃ u ∈ Ioo 0 1, turn (fun t => chord f (t,t+u)) = turn (fun t => vec (V (f t))) := by
  let P := fun u t => 0 < u → dir (chord f (t,t+u)) ≠ -dir (vec (V (f t)))
  have hp (t) (ht : t ∈ Icc 0 1) : ∀ᶠ z : Plane in 𝓝 (0,t), P z.1 z.2 := by
    obtain ⟨l,hl,U,hU,hm⟩ := h.ordered t ht
    have h₁ : ∀ᶠ z : Plane in 𝓝 (0,t), z.2 ∈ U := continuous_snd.continuousAt hU
    have h₂ : ∀ᶠ z : Plane in 𝓝 (0,t), z.2 + z.1 ∈ U :=
      (continuous_snd.add continuous_fst).continuousAt (show U ∈ 𝓝 (t+0) by simpa using hU)
    have h₃ : ∀ᶠ z : Plane in 𝓝 (0,t), 0 < l (V (f z.2)) :=
      (l.continuous.comp (hv.comp (h.cont.comp continuous_snd))).continuousAt (Ioi_mem_nhds hl)
    filter_upwards [h₁,h₂,h₃] with z hz hz' hz'' hu
    apply no_opposite _ hz''
    rw [map_sub]
    exact sub_pos.mpr (hm hz hz' (lt_add_of_pos_right _ hu))
  have hh := isCompact_Icc.eventually_forall_of_forall_eventually (P := P) hp
  obtain ⟨u,hu,hp⟩ := ((show ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one).and (hh.filter_mono nhdsWithin_le_nhds)).exists
  have hl := h.toSimple.step hu
  refine ⟨u,hu,hl.eq (h.field hv) ?_⟩
  intro t
  have hper : Periodic (fun t => (chord f (t,t+u),f t)) 1 := fun t => Prod.ext (hl.per t) (h.per t)
  obtain ⟨s,hs,he⟩ := hper.exists_mem_Ico₀ zero_lt_one t
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  rw [h₁,h₂]
  exact hp s (Ico_subset_Icc_self hs) hu.1

theorem Compatible.increment (h : Compatible V f) (hv : Continuous V) (hs : Secant f F c) :
    c = (turn (fun t => vec (V (f t))) : ℝ) * Real.pi := by
  obtain ⟨u,hu,he⟩ := h.step hv
  rw [hs.step h.toSimple hu,he]

/-- The time parameter slides across a point, carrying a short chord
from the incoming side to the outgoing side. -/
theorem OrderedAt.short {s : ℝ} (h : OrderedAt V f s) (hs : Secant f F c) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), |F (s-u,s) - F (s,s+u)| < Real.pi := by
  obtain ⟨l,_,U,hU,hm⟩ := h
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [Ioo_mem_nhdsGT (lt_min hd zero_lt_one)] with u hu
  have hd' := hu.2.trans_le (min_le_left ..)
  have h₁ := hu.2.trans_le (min_le_right ..)
  let I := Icc (s-u) s
  let g := fun t => (t,t+u)
  have hc : Continuous g := continuous_id.prodMk (continuous_id.add continuous_const)
  have hst (t : ℝ) : g t ∈ strip := ⟨by dsimp [g]; linarith [hu.1],by dsimp [g]; linarith⟩
  have hU' (t : ℝ) (ha : s-u ≤ t) (hb : t ≤ s+u) : t ∈ U := by
    apply hsub
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  have hpos (t) (ht : t ∈ I) : 0 < l (f (t+u) - f t) := by
    rw [map_sub,sub_pos]
    exact hm (hU' t ht.1 (by linarith [ht.2,hu.1]))
      (hU' _ (by linarith [ht.1,hu.1]) (by linarith [ht.2])) (lt_add_of_pos_right _ hu.1)
  have hop (x) (hx : x ∈ I) (y) (hy : y ∈ I) :
      (Circle.exp (F (g x)) : ℂ) ≠ -(Circle.exp (F (g y)) : ℂ) := by
    rw [hs.dir_eq _ (hst x),hs.dir_eq _ (hst y)]
    exact no_opposite (hpos x hx) (hpos y hy)
  have hh := oscillation (hs.cont.comp_continuous hc hst).continuousOn isPreconnected_Icc hop
    (right_mem_Icc.mpr (sub_le_self s hu.1.le)) (left_mem_Icc.mpr (sub_le_self s hu.1.le))
  simpa only [comp_apply,g,sub_add_cancel] using hh

theorem acute {z w : ℂ} (hn : z ≠ 0) (hw : w ≠ 0) (hd : ‖w-z‖ ≤ ‖w‖) :
    0 < (dir z / dir w).re := by
  have hq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hd
  have hz := Complex.normSq_pos.mpr hn
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hq hz
  have hpos : 0 < z.re * w.re + z.im * w.im := by nlinarith
  have hdiv : (dir z / dir w) = dir (z/w) := by
    simp [dir,div_div_div_comm]
  rw [hdiv,dir,Complex.div_ofReal_re,Complex.div_re,← add_div]
  exact div_pos (div_pos hpos (Complex.normSq_pos.mpr hw)) (norm_pos_iff.mpr (div_ne_zero hn hw))

theorem Simple.around (h : Simple f) {p : Plane} (hn : p ∉ range f) :
    Loop (fun t => vec (f t - p)) :=
  ⟨vec.continuous.comp (h.cont.sub continuous_const),fun t => congrArg (fun y => vec (y-p)) (h.per t),
    fun t he => hn ⟨t,sub_eq_zero.mp (vec.injective (he.trans (map_zero vec).symm))⟩⟩

theorem Compatible.estimate (h : Compatible V f) (hv : Continuous V) {p : Plane}
    (hn : p ∉ range f) :
    |2 * turn (fun t => vec (f t - p)) - turn (fun t => vec (V (f t)))| < 3 := by
  obtain ⟨F,c,hF⟩ := h.toSimple.secant
  let g := fun t => vec (f t - p)
  have hg : Loop g := h.toSimple.around hn
  obtain ⟨θ,hc,he,hθ⟩ := hg.lift
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    hg.cont.norm.continuousOn
  have hd (t) : ‖g s‖ ≤ ‖g t‖ := by
    obtain ⟨y,hy,hgy⟩ := hg.per.exists_mem_Ico₀ zero_lt_one t
    rw [hgy]
    exact hmin (Ico_subset_Icc_self hy)
  let φ := fun t => F (s,t) - θ t
  have hφ : ContinuousOn φ (Ioo s (s+1)) :=
    (hF.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ht)).sub hc.continuousOn
  have hpos (t) (ht : t ∈ Ioo s (s+1)) : 0 < (Circle.exp (φ t) : ℂ).re := by
    rw [show φ t = F (s,t) - θ t from rfl,Circle.exp_sub,Circle.coe_div,hF.dir_eq (s,t) ht,he]
    apply acute (h.toSimple.chord_nz (p := (s,t)) ht) (hg.nz t)
    rw [show g t - chord f (s,t) = g s by simp [g,chord,map_sub]]
    exact hd t
  have hop (x) (hx : x ∈ Ioo s (s+1)) (y) (hy : y ∈ Ioo s (s+1)) :
      (Circle.exp (φ x) : ℂ) ≠ -(Circle.exp (φ y) : ℂ) := by
    intro he'
    have hh := hpos x hx
    rw [he',Complex.neg_re] at hh
    exact (neg_pos.mp hh).not_gt (hpos y hy)
  have hsmall : ∀ᶠ u in 𝓝 (0 : ℝ), |θ (s-u) - θ (s+u)| < Real.pi := by
    apply (((hc.comp (continuous_const.sub continuous_id)).sub
      (hc.comp (continuous_const.add continuous_id))).abs.continuousAt.eventually_lt continuousAt_const)
    simpa using Real.pi_pos
  have hu : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨u,hu,ha,hb⟩ := (hu.and ((h.ordered s hs).short hF |>.and
    (hsmall.filter_mono nhdsWithin_le_nhds))).exists
  have h₁ : s+u ∈ Ioo s (s+1) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have h₂ : s-u+1 ∈ Ioo s (s+1) := ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have hh := oscillation hφ isPreconnected_Ioo hop h₁ h₂
  change |F (s,s-u+1) - θ (s-u+1) - (F (s,s+u) - θ (s+u))| < Real.pi at hh
  rw [hF.reverse (s-u) s (by linarith [hu.1]) h₂.1,hθ,h.increment hv hF,abs_lt] at hh
  rw [abs_lt] at ha hb
  have hq : |2 * (turn g : ℝ) - (turn (fun t => vec (V (f t))) : ℝ)| < 3 := by
    rw [abs_lt]
    constructor <;> nlinarith only [Real.pi_pos,hh.1,hh.2,ha.1,ha.2,hb.1,hb.2]
  exact_mod_cast hq

theorem Compatible.sign (h : Compatible V f) (hv : Continuous V) {p : Plane}
    (hn : p ∉ range f) :
    0 ≤ turn (fun t => vec (V (f t))) * turn (fun t => vec (f t - p)) := by
  have hh := abs_lt.mp (h.estimate hv hn)
  rw [mul_nonneg_iff]
  omega

end DulacOmin.Index
