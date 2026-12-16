module

public import DulacOmin.IndexFill

@[expose] public section

/-!
# The index sum on a simply connected planar domain

This proves the index sum used in *A common o-minimal structure for Dulac maps
and first returns*. Multiply the complex field
by a power of the displacement from one zero to cancel its local
index. Fill across a small disk avoiding the other marked points
and the loop. After finitely many such steps the field admits a
continuous angle on the whole domain by covering-space lifting.
-/

noncomputable section
open Set Filter Topology Function Dulac
namespace DulacOmin.Index

private theorem loop_comp {f : ℝ → Plane} {W : Plane → ℂ}
    (hf : Continuous f) (hp : Periodic f 1) (hc : Continuous W) (hn : ∀ t, W (f t) ≠ 0) :
    Loop (fun t => W (f t)) := ⟨hc.comp hf, fun t => congrArg W (hp t), hn⟩

private theorem disk_cont (x : Plane) (r : ℝ) : Continuous (diskPoint x r) :=
  diskPoint_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

private theorem rot_loop (x : Plane) {r : ℝ} (hr : 0 < r) :
    Loop (fun t => vec (diskPoint x r t - x)) := by
  apply loop_comp (W := fun y => vec (y - x)) (disk_cont x r) (diskPoint_periodic x r)
    (vec.continuous.comp (continuous_id.sub continuous_const))
  exact fun t => vec.map_ne_zero_iff.mpr (sub_ne_zero.mpr (diskPoint_ne x hr t))

private theorem turn_rot (x : Plane) {r : ℝ} (hr : 0 < r) :
    turn (fun t => vec (diskPoint x r t - x)) = 1 := by
  apply (rot_loop x hr).turn_eq (θ := fun t => 2 * Real.pi * t) (continuous_const.mul continuous_id)
  · intro t
    change (phase t : ℂ) = dir (vec (diskPoint x r t - x))
    rw [dir, diskPoint_norm x hr.le t, diskPoint_diff, Complex.real_smul]
    exact (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')).symm
  simp

/-- All points of the shrinking circle eventually lie in any given
neighborhood of the center. -/
private theorem disk_eventually {P : Plane → Prop} {x : Plane} (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t, P (diskPoint x r t) := by
  have hc : Continuous (fun w : ℝ × Circle => circlePoint x w.1 w.2) :=
    continuous_const.add (vec.symm.continuous.comp
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z ∈ (univ : Set Circle), P (circlePoint x r z) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    have h : circlePoint x 0 z = x := by simp [circlePoint]
    exact (hc.tendsto (0, z)).eventually (show ∀ᶠ y in 𝓝 (circlePoint x 0 z), P y by rw [h]; exact hp)
  exact he.mono fun r hr t => hr (phase t) (mem_univ _)

/-- A field without a zero at the center has zero index on small circles. -/
theorem turn_regular {W : Plane → ℂ} (hc : Continuous W) {x : Plane} (hn : W x ≠ 0) :
    ∀ᶠ r in 𝓝 (0 : ℝ), Loop (fun t => W (diskPoint x r t)) ∧
      turn (fun t => W (diskPoint x r t)) = 0 := by
  have hl : Loop (fun _ => W x) := ⟨continuous_const, fun _ => rfl, fun _ => hn⟩
  obtain ⟨θ, _, he, _⟩ := hl.lift
  have he' : turn (fun _ => W x) = 0 :=
    hl.turn_eq (θ := fun _ => θ 0) continuous_const (fun _ => he 0) (by simp)
  have hd : ContinuousAt (dir ∘ W) x :=
    hc.continuousAt.div (Complex.continuous_ofReal.comp hc.norm).continuousAt (by simpa using hn)
  have hne : dir (W x) ≠ -dir (W x) := by
    intro h
    have hn' : dir (W x) ≠ 0 := div_ne_zero hn (by simpa using hn)
    apply hn'
    linear_combination h / 2
  have h : ∀ᶠ y in 𝓝 x, W y ≠ 0 ∧ dir (W y) ≠ -dir (W x) :=
    ((hc.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hn).and
      ((hd.ne_iff_eventually_ne continuousAt_const).mp hne)
  filter_upwards [disk_eventually h] with r hr
  have hloop := loop_comp (disk_cont x r) (diskPoint_periodic x r) hc (fun t => (hr t).1)
  exact ⟨hloop, (hloop.eq hl fun t => (hr t).2).trans he'⟩

private theorem radius_avoids {x : Plane} {K : Set Plane} (hk : IsCompact K) (hx : x ∉ K) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ K, r < ‖vec (y - x)‖ := by
  apply hk.eventually_forall_of_forall_eventually
  intro y hy
  have hn : vec (y - x) ≠ 0 := vec.map_ne_zero_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hy hx))
  exact (isOpen_lt continuous_fst
    (vec.continuous.comp (continuous_snd.sub continuous_const)).norm).mem_nhds (norm_pos_iff.mpr hn)

variable {G : Set Plane} {f : ℝ → Plane}

private theorem turn_zero_domain (ho : IsOpen G) [SimplyConnectedSpace G] (hf : Continuous f)
    (hp : Periodic f 1) (hm : ∀ t, f t ∈ G) {W : Plane → ℂ} (hc : Continuous W)
    (hn : ∀ y ∈ G, W y ≠ 0) : turn (fun t => W (f t)) = 0 := by
  have := ho.locallyPathConnectedSpace
  let F := fun t => (⟨f t, hm t⟩ : G)
  have hF : Continuous F := hf.subtype_mk _
  obtain ⟨θ, hθ, he⟩ := angle_exists (A := G) (hc.comp continuous_subtype_val)
    (fun v => hn v.val v.property) (F 0)
  apply (loop_comp hf hp hc (fun t => hn _ (hm t))).turn_eq (θ := θ ∘ F)
    (hθ.comp hF) (fun t => he (F t))
  have heq : F 1 = F 0 := Subtype.ext (by simpa [F] using hp 0)
  simp [heq]

private def LocalIndex (W : Plane → ℂ) (x : Plane) (n : ℤ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), Loop (fun t => W (diskPoint x r t)) ∧
    turn (fun t => W (diskPoint x r t)) = n

/-- The multiplicative correction has winding zero about every
other marked point, where it is regular. -/
private theorem LocalIndex.correct {W W' L : Plane → ℂ} {x : Plane} {n : ℤ}
    (hw : LocalIndex W x n) (hl : Continuous L) (hn : L x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, W' y = W y * L y) : LocalIndex W' x n := by
  filter_upwards [hw, (turn_regular hl hn).filter_mono nhdsWithin_le_nhds,
    (disk_eventually he).filter_mono nhdsWithin_le_nhds] with r h₁ h₂ h₃
  rw [funext h₃]
  exact ⟨h₁.1.mul h₂.1, by rw [turn_mul h₁.1 h₂.1, h₁.2, h₂.2, add_zero]⟩

private theorem index_sum (ho : IsOpen G) [SimplyConnectedSpace G] (hf : Continuous f)
    (hp : Periodic f 1) (hm : ∀ t, f t ∈ G) (S : Finset Plane) (n : Plane → ℤ)
    (ha : ∀ t, f t ∉ S) {W : Plane → ℂ} (hc : Continuous W) (hn : ∀ y ∈ G, y ∉ S → W y ≠ 0)
    (hl : ∀ x ∈ S, n x ≤ 0 ∧ LocalIndex W x (n x)) :
    turn (fun t => W (f t)) = ∑ x ∈ S, n x * turn (fun t => vec (f t - x)) := by
  classical
  induction S using Finset.induction_on generalizing W with
  | empty =>
    simpa using turn_zero_domain ho hf hp hm hc (fun y hy => hn y hy (by simp))
  | insert x S hx ih =>
    obtain ⟨hx₀, hxL⟩ := hl x (Finset.mem_insert_self ..)
    have hfx (t) : f t ≠ x := fun h => ha t (Finset.mem_insert.mpr (.inl h))
    have hfs (t) : f t ∉ S := fun h => ha t (Finset.mem_insert_of_mem h)
    let K := (S : Set Plane) ∪ range f
    have hk : IsCompact K := by
      have he : f '' Icc 0 1 = range f := by simpa using hp.image_Icc zero_lt_one 0
      exact S.finite_toSet.isCompact.union (he ▸ isCompact_Icc.image hf)
    have hnx : x ∉ K := by
      rintro (h | ⟨t, ht⟩)
      · exact hx h
      · exact hfx t ht
    have hk' : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y ∈ K, r < ‖vec (y - x)‖ :=
      (radius_avoids hk hnx).filter_mono nhdsWithin_le_nhds
    obtain ⟨r, hr, ⟨hloop, hturn⟩, hdist⟩ := (eventually_mem_nhdsWithin.and (hxL.and hk')).exists
    change 0 < r at hr
    let L := fun y => vec (y - x) ^ (-n x)
    have hL : Continuous L := (vec.continuous.comp (continuous_id.sub continuous_const)).zpow₀
      (-n x) (fun _ => .inr (neg_nonneg.mpr hx₀))
    have hL' (y) (hy : y ≠ x) : L y ≠ 0 :=
      zpow_ne_zero _ (vec.map_ne_zero_iff.mpr (sub_ne_zero.mpr hy))
    have hzero : turn (fun t => W (diskPoint x r t) * L (diskPoint x r t)) = 0 := by
      unfold L
      rw [turn_mul hloop ((rot_loop x hr).zpow _), turn_zpow (rot_loop x hr), hturn, turn_rot x hr]
      simp
    obtain ⟨W', hc', hin, hout⟩ := fill_disk (W := fun y => W y * L y) hr (hc.mul hL)
      (hloop.mul ((rot_loop x hr).zpow _)) hzero
    have hn' (y) (hy : y ∈ G) (hys : y ∉ S) : W' y ≠ 0 := by
      by_cases h : ‖vec (y - x)‖ < r
      · exact hin y h
      rw [hout y (le_of_not_gt h)]
      have hne : y ≠ x := by
        rintro rfl
        exact h (by simpa using hr)
      exact mul_ne_zero (hn y hy (by simp [hne, hys])) (hL' y hne)
    have hl' (y) (hy : y ∈ S) : n y ≤ 0 ∧ LocalIndex W' y (n y) := by
      obtain ⟨h₁, h₂⟩ := hl y (Finset.mem_insert_of_mem hy)
      refine ⟨h₁, h₂.correct hL (hL' y (fun he => hx (he ▸ hy))) ?_⟩
      have he : ∀ᶠ z in 𝓝 y, r < ‖vec (z - x)‖ :=
        (isOpen_lt continuous_const (vec.continuous.comp (continuous_id.sub
          continuous_const)).norm).mem_nhds (hdist y (.inl hy))
      exact he.mono fun z hz => hout z hz.le
    have hi := ih hfs hc' hn' hl'
    have he : (fun t => W' (f t)) = fun t => W (f t) * vec (f t - x) ^ (-n x) :=
      funext fun t => hout (f t) (hdist _ (.inr (mem_range_self _))).le
    have ha' := loop_comp hf hp hc (fun t => hn _ (hm t) (ha t))
    have hb := loop_comp (W := fun y => vec (y - x)) hf hp
      (vec.continuous.comp (continuous_id.sub continuous_const))
      (fun t => vec.map_ne_zero_iff.mpr (sub_ne_zero.mpr (hfx t)))
    rw [he, turn_mul ha' (hb.zpow _), turn_zpow hb, neg_mul] at hi
    rw [Finset.sum_insert hx]
    linarith

/-- Winding of the field along any regular loop in the domain is
the sum of the equilibrium indices weighted by the windings of
the loop around those equilibria. -/
theorem index_sum_field {V : Plane → Plane} (hv : Continuous V) (ho : IsOpen G)
    [SimplyConnectedSpace G] (hn : Nonpositive V G) (hf : {x ∈ G | V x = 0}.Finite)
    (hc : Continuous f) (hp : Periodic f 1) (hm : ∀ t, f t ∈ G ∧ V (f t) ≠ 0) :
    ∃ (s : Finset Plane) (n : Plane → ℤ), (∀ x, x ∈ s ↔ x ∈ G ∧ V x = 0) ∧
      (∀ x ∈ s, n x ≤ 0 ∧ ∀ r, Isolates V G x r → diskIndex V x r = n x) ∧
      turn (fun t => vec (V (f t))) = ∑ x ∈ s, n x * turn (fun t => vec (f t - x)) := by
  classical
  let s := hf.toFinset
  have hs (x) : x ∈ s ↔ x ∈ G ∧ V x = 0 := hf.mem_toFinset
  have hl : ∀ x, ∃ n : ℤ, x ∈ s → n ≤ 0 ∧ (∀ r, Isolates V G x r → diskIndex V x r = n) ∧
      LocalIndex (vec ∘ V) x n := by
    intro x
    by_cases h : x ∈ s
    · obtain ⟨r, hr, hr'⟩ := hn x ((hs x).mp h).1 ((hs x).mp h).2
      refine ⟨diskIndex V x r, fun _ => ⟨hr', fun _ hq => hq.equal_index hr hv, ?_⟩⟩
      filter_upwards [eventually_mem_nhdsWithin, (eventually_lt_nhds hr.1).filter_mono
        nhdsWithin_le_nhds] with q hq hqr
      have hq' := hr.mono hq hqr.le
      exact ⟨hq'.loop hv, hq'.equal_index hr hv⟩
    exact ⟨0, fun hx => (h hx).elim⟩
  choose n hn' using hl
  refine ⟨s, n, hs, fun x hx => ⟨(hn' x hx).1, (hn' x hx).2.1⟩,
    index_sum ho hc hp (fun t => (hm t).1) s n ?_ (vec.continuous.comp hv) ?_
      (fun x hx => ⟨(hn' x hx).1, (hn' x hx).2.2⟩)⟩
  · exact fun t h => (hm t).2 ((hs _).mp h).2
  · exact fun y hy hys => vec.map_ne_zero_iff.mpr (fun he => hys ((hs _).mpr ⟨hy, he⟩))

/-- The sign information needed to exclude a returning trajectory. -/
theorem index_additivity {V : Plane → Plane} (hv : Continuous V) (ho : IsOpen G)
    [SimplyConnectedSpace G] (hn : Nonpositive V G) (hf : {x ∈ G | V x = 0}.Finite)
    (hc : Continuous f) (hp : Periodic f 1) (hm : ∀ t, f t ∈ G ∧ V (f t) ≠ 0) :
    ∃ (s : Finset Plane) (n : Plane → ℤ), (∀ x ∈ s, x ∈ G ∧ V x = 0 ∧ n x ≤ 0) ∧
      turn (fun t => vec (V (f t))) = ∑ x ∈ s, n x * turn (fun t => vec (f t - x)) := by
  obtain ⟨s, n, hs, hn', he⟩ := index_sum_field hv ho hn hf hc hp hm
  exact ⟨s, n, fun x hx => ⟨((hs x).mp hx).1, ((hs x).mp hx).2, (hn' x hx).1⟩, he⟩

end DulacOmin.Index
