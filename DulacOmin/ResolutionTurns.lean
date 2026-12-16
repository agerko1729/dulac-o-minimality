module

public import DulacOmin.ResolutionSquare
public import DulacOmin.IndexCrossings
public import DulacOmin.EndpointsTransport

@[expose] public section

/-!
# No repeated point in a topological saddle chart

The function `xy` separates nearby leaves. On each linear saddle
leaf, `|x| - |y|` separates points. After pullback by the orbital
homeomorphism this last coordinate is locally injective along every
regular trajectory. A continuous real function locally injective on
an interval cannot reverse its direction there.
-/

noncomputable section
open Set Function Filter Topology Dulac Dulac.Surface

namespace DulacOmin.Resolution

variable {U W : Set Plane} {V : Plane → Plane} {x y : Plane}

def along (p : Plane) := |p.1| - |p.2|

private theorem along_run (h : Runs linearSaddle W x y) (he : along x = along y) : x = y := by
  obtain ⟨t,γ,ht,h₀,h₁,hd⟩ := h
  have hf (s) (hs : s ∈ Icc 0 t) : HasDerivAt (fun t => (γ t).1) (1 * (γ s).1) s := by
    rw [one_mul]
    have hh := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hd s hs).1
    exact hh
  have hg (s) (hs : s ∈ Icc 0 t) : HasDerivAt (fun t => (γ t).2) ((-1) * (γ s).2) s := by
    rw [neg_one_mul]
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hd s hs).1
  have h₁' : y.1 = x.1 * Real.exp t := by
    simpa [h₀,h₁] using Transport.exp_end ht hf
  have h₂' : x.2 = y.2 * Real.exp t := by
    have heq : y.2 = x.2 / Real.exp t := by
      simpa [h₀,h₁,Real.exp_neg,div_eq_mul_inv] using Transport.exp_end ht hg
    exact ((eq_div_iff (Real.exp_ne_zero _)).mp heq).symm
  have hh := Real.one_lt_exp_iff.mpr ht
  unfold along at he
  rw [h₁',h₂',abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)] at he
  have hz : |x.1| + |y.2| = 0 := by nlinarith [abs_nonneg x.1,abs_nonneg y.2]
  have hx : x.1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg x.1,abs_nonneg y.2])
  have hy : y.2 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg x.1,abs_nonneg y.2])
  exact Prod.ext (by rw [h₁',hx,zero_mul]) (by rw [h₂',hy,zero_mul])

theorem along_leaf (h : Tangency.SameLeaf linearSaddle W x y) (he : along x = along y) : x = y := by
  rcases h with rfl | h | h
  · rfl
  · exact along_run h he
  exact (along_run h he.symm).symm

private theorem locally_injective {I : Set ℝ} {f : ℝ → ℝ} (hI : I.OrdConnected)
    (hc : ContinuousOn f I) (hi : ∀ t ∈ I, ∃ U ∈ 𝓝 t, InjOn f (U ∩ I)) : InjOn f I := by
  intro a ha b hb he
  by_contra hn
  have hs := hI.uIcc_subset ha hb
  obtain ⟨t,ht,hx⟩ := exists_isLocalExtr_uIoo hn (hc.mono hs) he
  obtain ⟨U,hU,hu⟩ := hi t (hs (uIoo_subset_uIcc_self ht))
  have hh (S : Set ℝ) (hS : S ∈ 𝓝 t) : ∃ l ∈ S, ∃ r ∈ S, f l < f t ∧ f t < f r := by
    obtain ⟨a',b',ht',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem hS (inter_mem hU (show uIoo a b ∈ 𝓝 t from isOpen_Ioo.mem_nhds ht)))
    obtain ⟨l,hl,hlt⟩ := exists_between ht'.1
    obtain ⟨r,htr,hr⟩ := exists_between ht'.2
    have H (x) (hx : x ∈ Icc l r) : x ∈ S ∧ x ∈ U ∩ I := by
      obtain ⟨h₁,h₂,h₃⟩ := hsub ⟨hl.trans_le hx.1,hx.2.trans_lt hr⟩
      exact ⟨h₁,h₂,hs (uIoo_subset_uIcc_self h₃)⟩
    have hlr := (hlt.trans htr).le
    have hl' := left_mem_Icc.mpr hlr
    have hr' := right_mem_Icc.mpr hlr
    have ht'' : t ∈ Icc l r := ⟨hlt.le,htr.le⟩
    rcases (hc.mono (fun x hx => (H x hx).2.2)).strictMonoOn_of_injOn_Icc' hlr
      (hu.mono (fun x hx => (H x hx).2)) with Hm | Hm
    · exact ⟨l,(H _ hl').1,r,(H _ hr').1,Hm hl' ht'' hlt,Hm ht'' hr' htr⟩
    exact ⟨r,(H _ hr').1,l,(H _ hl').1,Hm ht'' hr' htr,Hm hl' ht'' hlt⟩
  rcases hx with hmin | hmax
  · obtain ⟨l,hl,r,_,hlt,_⟩ := hh {s | f t ≤ f s} hmin
    exact hlt.not_ge hl
  obtain ⟨l,_,r,hr,_,htr⟩ := hh {s | f s ≤ f t} hmax
  exact htr.not_ge hr

def chartAlong (e : U ≃ₜ W) (x : Plane) : ℝ := by
  classical
  exact if h : x ∈ U then along (e ⟨x,h⟩) else 0

theorem OrbitalChart.injective {e : U ≃ₜ W} (h : OrbitalChart V U W e)
    (hv : ContinuousOn V U) {f : ℝ → Plane} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (V (f t)) t)
    (hn : ∀ t ∈ Icc a b, V (f t) ≠ 0) (hm : MapsTo f (Icc a b) U) : InjOn f (Icc a b) := by
  have hc : ContinuousOn f (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have he (z : U) : chartAlong e z = along (e z) := by simp [chartAlong,z.property]
  have hA : ContinuousOn (chartAlong e) U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hh : Continuous along := continuous_fst.abs.sub continuous_snd.abs
    exact (hh.comp (continuous_subtype_val.comp e.continuous)).congr fun x => (he x).symm
  have hval {s t} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s < t)
      (heq : chartAlong e (f s) = chartAlong e (f t)) : f s = f t := by
    have hr := Cone.subarc hst fun u hu =>
      ⟨hd u (Icc_subset_Icc hs.1 ht.2 hu),hm (Icc_subset_Icc hs.1 ht.2 hu)⟩
    let x : U := ⟨f s,hm hs⟩
    let y : U := ⟨f t,hm ht⟩
    have hxy := along_leaf (h x y hr) ((he x).symm.trans (heq.trans (he y)))
    exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  choose l hl using (fun x => Index.positive_coordinate (V x))
  have hdir : Index.Directed V U l f a b := Index.directed_of_deriv hd (hv.comp hc hm) hm
    (fun t ht => ⟨hl _ (hn t ht),hl _ (hn t ht)⟩)
  have hi : InjOn (chartAlong e ∘ f) (Icc a b) := by
    apply locally_injective ordConnected_Icc (hA.comp hc hm)
    intro t ht
    obtain ⟨S,hS,hm⟩ := hdir.mono t ht
    refine ⟨S,hS,fun x hx y hy heq => ?_⟩
    apply hm.injOn hx hy
    apply congrArg (l (f t))
    rcases lt_trichotomy x y with hh | rfl | hh
    · exact hval hx.2 hy.2 hh heq
    · rfl
    exact (hval hy.2 hx.2 hh heq.symm).symm
  exact fun _ hx _ hy heq => hi hx hy (congrArg (chartAlong e) heq)

end DulacOmin.Resolution
