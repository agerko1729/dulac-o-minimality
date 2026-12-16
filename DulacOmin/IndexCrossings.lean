module

public import DulacOmin.IndexArcs
public import DulacOmin.ReturnBounds

@[expose] public section

/-!
# A regular trajectory meets an embedded transversal at most once

For the index theorem of *A common o-minimal structure for Dulac maps and first
returns*, we orient the transversal to close the
trajectory segment. Each of its points has a unique velocity for this
parametrization, independent of the field velocity there. A linear
functional positive on both gives a common increasing coordinate at
every intersection. The shortest-return argument of `IndexArcs`
therefore works without counting intersections.
-/

noncomputable section
open Set Function Filter Topology Dulac Hilbert16

namespace DulacOmin.Index

local notation "L" => Plane →L[ℝ] ℝ
local notation "X₀" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "Y₀" => ContinuousLinearMap.snd ℝ ℝ ℝ

variable {V : Plane → Plane} {G : Set Plane} {l : Plane → L}
  {f g v : ℝ → Plane} {a b c : ℝ}

theorem positive_coordinate (x : Plane) : ∃ l : L, x ≠ 0 → 0 < l x := by
  refine ⟨x.1 • X₀ + x.2 • Y₀, fun h => ?_⟩
  change 0 < x.1 * x.1 + x.2 * x.2
  by_cases he : x.1 = 0
  · rw [he,zero_mul,zero_add]
    exact mul_self_pos.mpr fun hh => h (Prod.ext he hh)
  exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr he) (mul_self_nonneg _)

theorem common_coordinate {x y : Plane} (h : det x y ≠ 0) :
    ∃ l : L, 0 < l x ∧ 0 < l y := by
  let l := (y.2-x.2) • X₀ + (x.1-y.1) • Y₀
  have hx : l x = det x y := by change (y.2-x.2)*x.1 + (x.1-y.1)*x.2 = _; unfold det; ring
  have hy : l y = det x y := by change (y.2-x.2)*y.1 + (x.1-y.1)*y.2 = _; unfold det; ring
  exact ⟨det x y • l,by simpa [hx] using mul_self_pos.mpr h,by simpa [hy] using mul_self_pos.mpr h⟩

theorem directed_of_deriv (hd : ∀ t ∈ Icc a b, HasDerivAt f (v t) t)
    (hc : ContinuousOn v (Icc a b)) (hm : MapsTo f (Icc a b) G)
    (hl : ∀ t ∈ Icc a b, 0 < l (f t) (V (f t)) ∧ 0 < l (f t) (v t)) :
    Directed V G l f a b := by
  have hf : ContinuousOn f (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  refine ⟨hf,hm,fun t ht => (hl t ht).1,fun t ht => ?_⟩
  let q := l (f t)
  have HH : ∀ᶠ x in 𝓝[Icc a b] t, 0 < q (v x) :=
    (q.continuous.comp_continuousOn hc t ht) (Ioi_mem_nhds (hl t ht).2)
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhdsWithin_iff.mp HH
  refine ⟨Metric.ball t δ,Metric.ball_mem_nhds _ hδ,?_⟩
  apply strictMonoOn_of_deriv_pos ((convex_ball _ _).inter (convex_Icc _ _))
    ((q.continuous.comp_continuousOn hf).mono inter_subset_right)
  intro s hs
  have hs' := interior_subset hs
  rw [(q.hasFDerivAt.comp_hasDerivAt s (hd s hs'.2)).deriv]
  exact hh hs'

theorem directed_solution (hv : Continuous V) (hd : ∀ t ∈ Icc a b, HasDerivAt f (V (f t)) t)
    (hm : MapsTo f (Icc a b) G) (hl : ∀ t ∈ Icc a b, 0 < l (f t) (V (f t))) :
    Directed V G l f a b :=
  directed_of_deriv hd (hv.comp_continuousOn (fun t ht => (hd t ht).continuousAt.continuousWithinAt))
    hm (fun t ht => ⟨hl t ht,hl t ht⟩)

theorem NoLoop.inj (h : NoLoop V G) (hv : Continuous V)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (V (f t)) t) (hn : ∀ t ∈ Icc a b, V (f t) ≠ 0)
    (hm : MapsTo f (Icc a b) G) : InjOn f (Icc a b) := by
  choose l hl using (fun x => positive_coordinate (V x))
  exact (directed_solution (l := l) hv hd hm (fun t ht => hl _ (hn t ht))).inj h

theorem NoLoop.join (h : NoLoop V G) (hv : Continuous V) (hab : a < b) (hbc : b < c)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (V (f t)) t) (hn : ∀ t ∈ Icc a b, V (f t) ≠ 0)
    (hm : MapsTo f (Icc a b) G) (hg : ∀ t ∈ Icc b c, HasDerivAt g (v t) t)
    (hc : ContinuousOn v (Icc b c)) (hi : InjOn g (Icc b c)) (hu : MapsTo g (Icc b c) G)
    (htr : ∀ t ∈ Icc b c, det (V (g t)) (v t) ≠ 0) (he : g b = f b) : f a ≠ g c := by
  have hex (z : Plane) : ∃ l : L, (V z ≠ 0 → 0 < l (V z)) ∧
      ∀ t ∈ Icc b c, g t = z → 0 < l (V z) ∧ 0 < l (v t) := by
    by_cases hz : z ∈ g '' Icc b c
    · obtain ⟨s,hs,rfl⟩ := hz
      obtain ⟨l,hl,hl'⟩ := common_coordinate (htr s hs)
      exact ⟨l,fun _ => hl,fun _ ht he => ⟨hl,by rw [hi ht hs he]; exact hl'⟩⟩
    obtain ⟨l,hl⟩ := positive_coordinate (V z)
    exact ⟨l,hl,fun t ht he => (hz ⟨t,ht,he⟩).elim⟩
  choose l hl hlg using hex
  let q := fun t => if t ≤ b then f t else g t
  have hleft : EqOn q f (Icc a b) := fun _ ht => ite_eq_left ht.2
  have hright : EqOn q g (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht
    · simp [q,he]
    exact ite_eq_right ht.not_ge
  have h₁ := (directed_solution (l := l) hv hf hm (fun t ht => hl _ (hn t ht))).congr hleft
  have h₂ := (directed_of_deriv (l := l) hg hc hu (fun t ht => hlg _ _ ht rfl)).congr hright
  have hj := (h₁.join h₂ hab.le hbc.le).inj h
  intro he'
  have hac := hab.trans hbc
  exact hac.ne (hj (left_mem_Icc.mpr hac.le) (right_mem_Icc.mpr hac.le)
    ((hleft (left_mem_Icc.mpr hab.le)).trans (he'.trans (hright (right_mem_Icc.mpr hbc.le)).symm)))

theorem NoLoop.cross (h : NoLoop V G) (hv : Continuous V)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (V (f t)) t) (hn : ∀ t ∈ Icc a b, V (f t) ≠ 0)
    (hm : MapsTo f (Icc a b) G) {I : Set ℝ} (hI : I.OrdConnected)
    (hg : ∀ t ∈ I, HasDerivAt g (v t) t) (hc : ContinuousOn v I) (hi : InjOn g I)
    (hu : MapsTo g I G) (htr : ∀ t ∈ I, det (V (g t)) (v t) ≠ 0) :
    (f '' Icc a b ∩ g '' I).Subsingleton := by
  have H (x y s t : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y)
      (hs : s ∈ I) (ht : t ∈ I) (h₀ : g s = f y) (h₁ : g t = f x) : False := by
    have hts : t-s ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp he,h₀] at h₁
      exact hxy.ne' (h.inj hv hf hn hm hy hx h₁)
    let p := fun w => s + (t-s)*(w-y)
    have hp₀ : p y = s := by simp [p]
    have hp₁ : p (y+1) = t := by simp [p]
    have hpc : Continuous p := by fun_prop
    have hpd (w) : HasDerivAt p (t-s) w := by
      simpa [p] using (((hasDerivAt_id w).sub_const y).const_mul (t-s)).const_add s
    have hpi : Injective p := fun x y h =>
      sub_left_inj.mp (mul_left_cancel₀ hts (add_left_cancel h))
    have hps : MapsTo p (Icc y (y+1)) I := by
      intro w hw
      rcases le_total s t with hh | hh
      · apply hI.out hs ht
        constructor <;> dsimp [p] <;> nlinarith [hw.1,hw.2]
      apply hI.out ht hs
      constructor <;> dsimp [p] <;> nlinarith [hw.1,hw.2]
    let v' := fun w => (t-s) • v (p w)
    have hd (w) (hw : w ∈ Icc y (y+1)) : HasDerivAt (g ∘ p) (v' w) w :=
      (hg _ (hps hw)).scomp w (hpd w)
    have hdet (w) (hw : w ∈ Icc y (y+1)) : det (V ((g ∘ p) w)) (v' w) ≠ 0 := by
      rw [show det (V ((g ∘ p) w)) (v' w) = (t-s) * det (V (g (p w))) (v (p w)) by
        dsimp [v',det]; ring]
      exact mul_ne_zero hts (htr _ (hps hw))
    have hsub := Icc_subset_Icc hx.1 hy.2
    have hh := h.join hv hxy (lt_add_one y) (fun w hw => hf w (hsub hw))
      (fun w hw => hn w (hsub hw)) (fun w hw => hm (hsub hw)) hd
      ((hc.comp hpc.continuousOn hps).const_smul (t-s)) (hi.comp hpi.injOn hps)
      (hu.comp hps) hdet (by simpa only [comp_apply,hp₀] using h₀)
    exact hh (by simpa only [comp_apply,hp₁] using h₁.symm)
  rintro _ ⟨⟨x,hx,rfl⟩,⟨t,ht,he⟩⟩ _ ⟨⟨y,hy,rfl⟩,⟨s,hs,hk⟩⟩
  rcases lt_trichotomy x y with hh | rfl | hh
  · exact (H x y s t hx hy hh hs ht hk he).elim
  · rfl
  exact (H y x t s hy hx hh ht hs he hk).elim

theorem transverse_injective {I : Set ℝ} (hI : I.OrdConnected)
    (hg : ∀ t ∈ I, HasDerivAt g (v t) t) (htr : ∀ t ∈ I, det (V (g t)) (v t) ≠ 0)
    (hz : ∀ t ∈ I, (V (g t)).1 = 0) : InjOn g I := by
  have H (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) (hh : x < y) (he : g x = g y) : False := by
    have hd (w) (hw : w ∈ Icc x y) := (X₀).hasFDerivAt.comp_hasDerivAt w (hg _ (hI.out hx hy hw))
    obtain ⟨w,hw,h₀⟩ := exists_deriv_eq_zero hh
      (show ContinuousOn ((X₀) ∘ g) (Icc x y) from fun w hw => (hd w hw).continuousAt.continuousWithinAt)
      (congrArg (X₀) he)
    rw [(hd w (Ioo_subset_Icc_self hw)).deriv] at h₀
    change (v w).1 = 0 at h₀
    have hw' := hI.out hx hy (Ioo_subset_Icc_self hw)
    exact htr w hw' (by simp [det,hz w hw',h₀])
  exact fun x hx y hy he => le_antisymm
    (le_of_not_gt (fun hh => H y x hy hx hh he.symm)) (le_of_not_gt (fun hh => H x y hx hy hh he))

theorem NoLoop.fewCrossings (h : NoLoop V G) (hv : Continuous V) : Returns.FewCrossings V G := by
  intro γ t hγ h₀ h₁
  have hm : MapsTo γ (Icc 0 t) G := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hs'
    · exact h₀
    rcases hs.2.eq_or_lt with rfl | hs''
    · exact h₁
    exact hγ.inside _ ⟨hs',hs''⟩
  refine ⟨(h.inj hv hγ.deriv hγ.regular hm).mono Ioo_subset_Icc_self,?_⟩
  rintro _ ⟨I,g,v,rfl,hI,hg,hc,ht⟩ hG hz
  have hi := transverse_injective hI hg ht (fun w hw => hz _ (mem_image_of_mem _ hw))
  exact (h.cross hv hγ.deriv hγ.regular hm hI hg hc hi (image_subset_iff.mp hG) ht).anti
    (inter_subset_inter (image_mono Ioo_subset_Icc_self) Subset.rfl)

end DulacOmin.Index
