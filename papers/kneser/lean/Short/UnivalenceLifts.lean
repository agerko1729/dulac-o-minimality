import Short.UnivalenceBranch
import Short.UnivalenceReal

noncomputable section
namespace Short.Kneser
open Set Filter Function Metric
open scoped Topology
variable {L : ℂ} {F : ℂ → ℂ} {p q : ℂ × ℤ} {y : ℂ}

/-- Every target near the value of a preimage has a lift in its chart. -/
theorem EndMap.lift_near (H : EndMap L F) (hp : p ∈ fiber L.re F y)
    {U : Set ℂ} (hU : U ∈ 𝓝 p.1) :
    ∀ᶠ t in 𝓝 y, ∃ u ∈ U, F u + p.2 = t ∧ foldPoint L.re p.2 u ∈ fiber L.re F t := by
  let V := {u ∈ U | foldPoint L.re p.2 u ∈ fiber L.re F (F u + p.2)}
  have hV : V ∈ 𝓝 p.1 := Filter.Eventually.and hU (H.fold_mem p.2 hp.1)
  have hi : F '' V ∈ 𝓝 (F p.1) := H.open_at (H.pt.tile_subset hp.1) (image_mem_map hV)
  have ht : Tendsto (fun t : ℂ => t - (p.2:ℂ)) (𝓝 y) (𝓝 (F p.1)) := by
    rw [← hp.2]
    simpa using (tendsto_id (x := 𝓝 (F p.1 + p.2))).sub_const (p.2 : ℂ)
  filter_upwards [ht.eventually hi] with t ht
  obtain ⟨u,hu,he⟩ := ht
  have he' := eq_sub_iff_add_eq.mp he
  exact ⟨u,hu.1,he',he' ▸ hu.2⟩

private theorem exp_inj (pt : IsUpperFixed L) {x z : ℂ}
    (hx : ‖x‖ < Real.exp L.re) (hz : ‖z‖ < Real.exp L.re)
    (he : Complex.exp x = Complex.exp z) : x = z := by
  have hπ (w : ℂ) (hw : ‖w‖ < Real.exp L.re) : -Real.pi < w.im ∧ w.im < Real.pi :=
    abs_lt.mp ((Complex.abs_im_le_norm w).trans_lt (hw.trans pt.re.exp_lt_pi))
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (hπ x hx).1 (hπ x hx).2.le (hπ z hz).1 (hπ z hz).2.le he

private theorem fold_inj (pt : IsUpperFixed L) {x z : ℂ}
    (hx : ‖x‖ < Real.exp L.re) (hz : ‖z‖ < Real.exp L.re) (k : ℤ)
    (he : foldPoint L.re k x = foldPoint L.re k z) : x = z := by
  unfold foldPoint at he
  split_ifs at he
  · exact exp_inj pt hx hz (Prod.mk.inj he).1
  · have hh := (Prod.mk.inj he).2
    omega
  · have hh := (Prod.mk.inj he).2
    omega
  · exact (Prod.mk.inj he).1

private theorem exp_ne_tile {a : ℝ} {u v : ℂ} (hu : u ∈ tile a) (hv : v ∈ tile a) :
    Complex.exp u ≠ v := by
  intro e
  have h := Real.exp_le_exp.mpr hu.1
  rw [← Complex.norm_exp,e] at h
  exact h.not_gt hv.2

private theorem fold_separate (pt : IsUpperFixed L)
    (hp : p ∈ fiber L.re F y) (hq : q ∈ fiber L.re F y) (hpq : p ≠ q) :
    ∃ U ∈ 𝓝 p.1, ∃ V ∈ 𝓝 q.1,
      ∀ u ∈ U, ∀ v ∈ V, foldPoint L.re p.2 u ≠ foldPoint L.re q.2 v := by
  have h₁ : p.1 ≠ q.1 := by
    intro he
    apply hpq
    apply Prod.ext he
    have h := hp.2.trans hq.2.symm
    rw [he] at h
    exact Int.cast_injective (add_left_cancel h)
  have h₂ : Complex.exp p.1 ≠ Complex.exp q.1 :=
    fun h => h₁ (exp_inj pt hp.1.2 hq.1.2 h)
  have near {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) (hne : f p.1 ≠ g q.1) :
      ∀ᶠ w : ℂ × ℂ in 𝓝 (p.1,q.1), f w.1 ≠ g w.2 := by
    have hc : Continuous (fun w : ℂ × ℂ => f w.1 - g w.2) :=
      (hf.comp continuous_fst).sub (hg.comp continuous_snd)
    exact (hc.continuousAt.eventually_ne (sub_ne_zero.mpr hne)).mono (fun _ hn => sub_ne_zero.mp hn)
  have hd : ∀ᶠ w : ℂ × ℂ in 𝓝 (p.1,q.1), foldPoint L.re p.2 w.1 ≠ foldPoint L.re q.2 w.2 := by
    filter_upwards [near continuous_id continuous_id h₁,near Complex.continuous_exp Complex.continuous_exp h₂,
      near Complex.continuous_exp continuous_id (exp_ne_tile hp.1 hq.1),
      near continuous_id Complex.continuous_exp (exp_ne_tile hq.1 hp.1).symm] with w h1 h2 h3 h4 he
    unfold foldPoint at he
    split_ifs at he
    · exact h2 (Prod.mk.inj he).1
    · exact h3 (Prod.mk.inj he).1
    · exact h4 (Prod.mk.inj he).1
    · exact h1 (Prod.mk.inj he).1
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hd
  exact ⟨U,hU,V,hV,fun u hu v hv => hUV (show (u,v) ∈ U ×ˢ V from ⟨hu,hv⟩)⟩

theorem EndMap.two_near (H : EndMap L F)
    (hp : p ∈ fiber L.re F y) (hq : q ∈ fiber L.re F y) (hpq : p ≠ q) :
    ∀ᶠ t in 𝓝 y, t ∉ SimpleValues L F := by
  obtain ⟨U,hU,V,hV,hsep⟩ := fold_separate H.pt hp hq hpq
  filter_upwards [H.lift_near hp hU,H.lift_near hq hV] with t ⟨u,hu,_,he⟩ ⟨v,hv,_,hf⟩
  rintro ⟨r,_,_,hr⟩
  exact hsep u hu v hv ((hr _ he).trans (hr _ hf).symm)

theorem EndMap.critical_near (H : EndMap L F) (hp : p ∈ fiber L.re F y)
    (hd : deriv F p.1 = 0) : ∀ᶠ t in 𝓝 y, t ∉ SimpleValues L F := by
  let U := {w : ℂ | ‖w‖ < Real.exp L.re ∧ foldPoint L.re p.2 w ∈ fiber L.re F (F w + p.2)}
  have hU : U ∈ 𝓝 p.1 :=
    (continuous_norm.continuousAt.eventually_lt continuousAt_const hp.1.2).and (H.fold_mem p.2 hp.1)
  let V := {w ∈ U | F w ≠ F p.1 → ∃ u ∈ U, u ≠ w ∧ F u = F w}
  have hz := H.pt.tile_subset hp.1
  have hV : V ∈ 𝓝 p.1 :=
    Filter.Eventually.and hU (companion (H.analytic _ hz) (H.nonconstant hz) hd hU)
  filter_upwards [H.lift_near hp hV] with t ⟨w,hw,he,hf⟩
  rintro ⟨r,_,hreg,hr⟩
  rcases eq_or_ne (F w) (F p.1) with h|h
  · have ht : y = t := by rw [← hp.2,← h,he]
    rw [ht] at hp
    exact hreg ((hr p hp) ▸ hd)
  obtain ⟨u,hu,hn,huw⟩ := hw.2 h
  have hg : foldPoint L.re p.2 u ∈ fiber L.re F t := by rw [← he,← huw]; exact hu.2
  exact hn (fold_inj H.pt hu.1 hw.1.1 p.2 ((hr _ hg).trans (hr _ hf).symm))

theorem EndMap.regular_near (H : EndMap L F) {z : ℂ} (hz : z ∈ tile L.re)
    (hr : deriv F z ≠ 0) (k : ℤ) : ∀ᶠ w in 𝓝 z, deriv F (foldPoint L.re k w).1 ≠ 0 := by
  have ha := H.analytic z (H.pt.tile_subset hz)
  have hl := ha.deriv.continuousAt.eventually_ne hr
  rcases eq_or_lt_of_le hz.1 with he|he
  · have hx := H.analytic _ (H.pt.exp_seam hz he.symm)
    have hd := hx.differentiableAt.hasDerivAt.comp z (Complex.hasDerivAt_exp z)
    have hh : (F ∘ Complex.exp) =ᶠ[𝓝 z] (fun w => F w + 1) := H.seam _ hz he.symm
    have heq := hd.unique ((ha.differentiableAt.hasDerivAt.add_const 1).congr_of_eventuallyEq hh)
    have hne : deriv F (Complex.exp z) ≠ 0 := by
      intro e
      rw [e,zero_mul] at heq
      exact hr heq.symm
    filter_upwards [hl,(Complex.continuous_exp.tendsto z).eventually
      (hx.deriv.continuousAt.eventually_ne hne)] with w h1 h2
    unfold foldPoint
    split_ifs <;> assumption
  · filter_upwards [hl,continuousAt_const.eventually_lt Complex.continuous_re.continuousAt he]
      with w h1 h2
    rw [foldPoint,ite_eq_right h2.le.not_gt]
    exact h1

end Short.Kneser
