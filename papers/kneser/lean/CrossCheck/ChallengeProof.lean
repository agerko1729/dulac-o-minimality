import Challenge
import Short

noncomputable section
open Set Short.Kneser
namespace KneserChallenge
set_option autoImplicit false

private def symbols : language.LHom Short.Full.lang where
  onFunction := fun {_} f => match f with
    | .constant c => .real c
    | .plus => .add
    | .times => .mul
    | .minus => .neg
    | .exp => .exp
    | .restricted f h => .analytic f h
    | .tet => .tetration
  onRelation := fun {_} r => match r with
    | .lt => .lt

private theorem direct {U : ℝ → ℝ} (hz : ∀ t, t ≤ -2 → U t = 0)
    (ho : Short.Full.OMinimal U) : OMinimal U := by
  let _ := expansion U
  let _ := Short.Full.model U
  let _ : symbols.IsExpansionOn ℝ := {
    map_onFunction := by
      intro n f v
      cases f <;> try rfl
      change (if -2 < v 0 then U (v 0) else 0) = U (v 0)
      by_cases h : -2 < v 0
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, hz _ (le_of_not_gt h)]
    map_onRelation := by intro n r v; cases r; rfl }
  intro s hs
  exact ho s (Set.Definable.map_expansion hs symbols)

private theorem normalized {Ψ : ℝ → ℝ} (h : Coordinate Ψ) :
    ∃ L F, RegionData L F ∧ ∀ x ∈ Icc L.re (Real.exp L.re), F x = (Ψ x : ℂ) - 2 := by
  obtain ⟨hn, _, _, L, F, he, hp, hπ, han, hi, hr, hs⟩ := h
  have pt : IsUpperFixed L := ⟨he, hp, hπ⟩
  have h1 : (1 : ℝ) ∈ Icc L.re (Real.exp L.re) :=
    ⟨pt.re.lt_one.le, by linarith [Real.add_one_le_exp L.re, pt.re.pos]⟩
  refine ⟨L, fun z => F z - 2, ⟨he, hp, hπ, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun z hz => (han z hz).sub analyticAt_const
  · exact fun x hx y hy e => hi hx hy (sub_left_inj.mp e)
  · have hF : F 1 = 2 := by simpa [hn] using hr 1 h1
    simp [hF]
  · intro x hx
    simp [hr x hx]
  · intro z hz hb
    change F (Complex.exp z) - 2 = F z - 2 + 1
    rw [hs z hz hb]
    ring
  · exact fun x hx => congrArg (fun w : ℂ => w - 2) (hr x hx)

private theorem unique {Ψ Φ : ℝ → ℝ} (h : Coordinate Ψ) (g : Coordinate Φ) : Ψ = Φ := by
  obtain ⟨L, F, hf, hF⟩ := normalized h
  obtain ⟨M, G, hg, hG⟩ := normalized g
  obtain ⟨rfl, eq⟩ := map_unique L M F G hf hg
  have pt : IsUpperFixed L := ⟨hf.1, hf.2.1, hf.2.2.1⟩
  funext x
  apply real_induction (P := fun y => Ψ y = Φ y) (a := L.re) _ _ x
  · intro y hy
    have hy' : y ∈ Icc L.re (Real.exp L.re) := ⟨hy.1, hy.2.le⟩
    have e := eq (pt.tile_subset (pt.re.mem_real hy))
    rw [hF y hy', hG y hy'] at e
    exact Complex.ofReal_injective (sub_left_inj.mp e)
  · intro y
    rw [h.2.2.1, g.2.2.1, add_left_inj]

private theorem inverse_unique {Ψ U V : ℝ → ℝ} (hu : Inverse Ψ U) (hv : Inverse Ψ V) :
    U = V := by
  funext t
  rcases lt_or_ge (-2 : ℝ) t with h | h
  · rw [hu.1 t h, hv.1 t h]
  · rw [hu.2 t h, hv.2 t h]

private theorem reflect {Ψ : ℝ → ℝ} (h : UpperCoordinate Ψ) : Coordinate Ψ := by
  obtain ⟨hn, ha, he, L, F, hl, hp, hπ, han, hr, hm, hs, hpos, hupper, hedge⟩ := h
  have pt : IsUpperFixed L := ⟨hl, hp, hπ⟩
  have seg (z : ℂ) (hz : z ∈ region L) : z.re ∈ Icc L.re (Real.exp L.re) :=
    ⟨hz.1, (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      (hz.2.1.trans_eq pt.radius))⟩
  have axis (z : ℂ) (hz : z ∈ region L) (h0 : z.im = 0) : F z = (Ψ z.re : ℂ) :=
    (congrArg F (show z = (z.re : ℂ) from Complex.ext rfl h0)).trans (hr _ (seg z hz))
  have up (z w : ℂ) (hz : z ∈ region L) (hw : w ∈ region L)
      (eq : F z = F w) (h : 0 < z.im) : z = w := by
    have hw' : 0 < (F w).im := eq ▸ hpos z hz h
    rcases lt_trichotomy w.im 0 with hlo | h0 | hhi
    · have hh := hpos _ (star_mem_initialRegion hw) (show 0 < (star w).im from neg_pos.mpr hlo)
      rw [hs w hw] at hh
      exact (not_lt_of_ge hw'.le (neg_pos.mp hh)).elim
    · rw [axis w hw h0, Complex.ofReal_im] at hw'
      exact (lt_irrefl _ hw').elim
    · exact hupper ⟨hz, h⟩ ⟨hw, hhi⟩ eq
  have down (z w : ℂ) (hz : z ∈ region L) (hw : w ∈ region L)
      (eq : F z = F w) (h : z.im < 0) : z = w := by
    have e := up (star z) (star w) (star_mem_initialRegion hz) (star_mem_initialRegion hw)
      (by rw [hs z hz, hs w hw, eq]) (neg_pos.mpr h)
    simpa using congrArg star e
  refine ⟨hn, ha, he, L, F, hl, hp, hπ, han, ?_, hr, ?_⟩
  · intro z hz w hw eq
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact down z w hz hw eq h
    · rcases lt_trichotomy w.im 0 with h' | h' | h'
      · exact (down w z hw hz eq.symm h').symm
      · rw [axis z hz h, axis w hw h'] at eq
        exact Complex.ext (hm.injOn (seg z hz) (seg w hw) (Complex.ofReal_injective eq))
          (h.trans h'.symm)
      · exact (up w z hw hz eq.symm h').symm
    · exact up z w hz hw eq h
  · intro z hz hb
    have ht : z ∈ tile L.re := ⟨hz.ge, hb.trans_eq pt.radius⟩
    rcases lt_trichotomy z.im 0 with h | h | h
    · have e := hedge (star z) hz (by rwa [norm_star]) (neg_pos.mpr h)
      rw [show Complex.exp (star z) = star (Complex.exp z) from Complex.exp_conj z,
        hs _ (pt.exp_seam ht hz), hs z (pt.tile_subset ht)] at e
      simpa using congrArg star e
    · have e : z = (L.re : ℂ) := Complex.ext hz h
      have hs' : L.re ≤ Real.exp L.re := by linarith [Real.add_one_le_exp L.re]
      rw [e, ← Complex.ofReal_exp, hr _ ⟨hs', le_rfl⟩, hr _ ⟨le_rfl, hs'⟩, he]
      simp
    · exact hedge z hz hb h

private theorem upper {A : ℝ → ℝ} (h : InitialData A) : UpperCoordinate (fun x => A x + 2) := by
  obtain ⟨ha, hn, he, L, F, hl, hp, hπ, han, hi, hr⟩ := h
  have pt : IsUpperFixed L := ⟨hl, hp, hπ⟩
  have hu := isUnivalentAbel_of_initialRegion ha hn he pt han hi hr
  have H := initialMap_of_real pt han hi hr he
  refine ⟨by simp [hn], fun x => (ha x).add analyticAt_const, ?_,
    L, fun z => F z + 2, hl, hp, hπ, fun z hz => (han z hz).add analyticAt_const,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change A (Real.exp x) + 2 = A x + 2 + 1
    rw [he]
    ring
  · intro x _
    simp [hr]
  · exact fun _ _ _ _ h => add_lt_add_left (hu.strictMono h) 2
  · intro z hz
    simpa using H.reflection hr z hz
  · intro z hz h
    simpa using H.positive hu hr z hz h
  · exact fun x hx y hy e => hi hx.1 hy.1 (add_right_cancel e)
  · intro z hz hb _
    have e := (H.seam z ⟨hz.ge, hb.trans_eq pt.radius⟩ hz).self_of_nhds
    change F (Complex.exp z) + 2 = F z + 2 + 1
    rw [e]
    ring

theorem verified : Statement := by
  obtain ⟨_, ⟨_, _, A, _, _, hA, hs, hi⟩, _, _, hn, he, ha, hz, hb, _, _, ho⟩ :=
    realization
  have hc := (spec_iff A).mp hs
  let Ψ := fun x => A x + 2
  have hu : UpperCoordinate Ψ := upper hA
  have hΨ := reflect hu
  refine ⟨⟨Ψ, hΨ, fun _ h => unique h hΨ⟩, ?_, ?_⟩
  · exact fun Φ => ⟨reflect, fun h => (unique h hΨ).symm ▸ hu⟩
  intro Φ hΦ
  rw [unique hΦ hΨ]
  have hm : StrictMono Ψ := fun x y h => add_lt_add_left (hc.strictMono h) 2
  have hright (t : ℝ) (ht : -2 < t) : Ψ (T t) = t + 2 := by
    obtain ⟨x, rfl⟩ : t ∈ range A := by rw [hc.range_eq]; exact ht
    rw [hi]
  have hrange : range Ψ = Ioi 0 := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      have h : A x ∈ Ioi (-2) := hc.range_eq ▸ mem_range_self x
      change -2 < A x at h
      change 0 < A x + 2
      linarith
    · intro y hy
      change 0 < y at hy
      exact ⟨T (y - 2), (hright _ (by linarith)).trans (sub_add_cancel y 2)⟩
  have hinv : Inverse Ψ T := by
    refine ⟨?_, hz⟩
    intro t ht
    rw [← hright t ht, Function.leftInverse_invFun hm.injective]
  refine ⟨hm, hrange, ⟨T, hinv, fun _ h => inverse_unique h hinv⟩, ?_⟩
  intro U hU
  rw [inverse_unique hU hinv]
  refine ⟨hright, fun x => by simp [Ψ, hi], hn, he, ha, ?_, hb, direct hz ho⟩
  have hh (x : ℝ) : Ψ (halfIterate Ψ T x) = Ψ x + 1/2 := by
    have hx : Ψ x ∈ Ioi 0 := hrange ▸ mem_range_self x
    change 0 < Ψ x at hx
    rw [halfIterate, hright _ (by linarith)]
    ring
  funext x
  apply hm.injective
  rw [Function.comp_apply, hh, hh, hΨ.2.2.1]
  ring

end KneserChallenge
