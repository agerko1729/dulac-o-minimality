module

public import DulacOmin.ResolutionLift
public import DulacOmin.ResolutionSides
public import DulacOmin.EndpointsRegular

@[expose] public section

/-!
# Small rectangles and their projected boundaries

Near an elementary singularity the passage restriction argument
adapts the proof of `Transport.firstHit_iff`. At a regular point
we use the finite time window from `EndpointsRegular`. All four
sides project to compact analytic arcs, including any side that
collapses to a point.
-/

noncomputable section
open Set Filter Function Topology Dulac Dulac.Surface Hilbert16.Interior.Bridge
namespace DulacOmin.Resolution

def OpenRectangle (K : Set Plane) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ c < d ∧ K = Ioo a b ×ˢ Ioo c d

variable {T : Set Atom} {V : Plane → Plane} {K U C : Set Plane}

theorem OpenRectangle.isOpen (h : OpenRectangle K) : IsOpen K := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  exact isOpen_Ioo.prod isOpen_Ioo

theorem OpenRectangle.compact (h : OpenRectangle K) : IsCompact (closure K) := by
  obtain ⟨_, _, _, _, hab, hcd, rfl⟩ := h
  rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne]
  exact isCompact_Icc.prod isCompact_Icc

theorem OpenRectangle.definable (h : OpenRectangle K) : Definable T K := by
  obtain ⟨a, b, c, d, hab, hcd, rfl⟩ := h
  let k := DefMap.var (T := T) (X := Plane)
  exact (((DefMap.const a).less k.fst).inter (k.fst.less (DefMap.const b))).inter
    (((DefMap.const c).less k.snd).inter (k.snd.less (DefMap.const d)))

theorem exists_rectangle {x : Plane} (h : U ∈ 𝓝 x) :
    ∃ K, OpenRectangle K ∧ x ∈ K ∧ closure K ⊆ U := by
  obtain ⟨P, hP, Q, hQ, he⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hP
  obtain ⟨c, d, ⟨hc, hd⟩, hcd⟩ := mem_nhds_iff_exists_Ioo_subset.mp hQ
  obtain ⟨a', h₁, h₁'⟩ := exists_between ha
  obtain ⟨b', h₂, h₂'⟩ := exists_between hb
  obtain ⟨c', h₃, h₃'⟩ := exists_between hc
  obtain ⟨d', h₄, h₄'⟩ := exists_between hd
  refine ⟨Ioo a' b' ×ˢ Ioo c' d', ⟨a', b', c', d', h₁'.trans h₂, h₃'.trans h₄, rfl⟩,
    ⟨⟨h₁', h₂⟩, h₃', h₄⟩, ?_⟩
  rw [closure_prod_eq, closure_Ioo (h₁'.trans h₂).ne, closure_Ioo (h₃'.trans h₄).ne]
  exact fun z hz => he ⟨hab ⟨h₁.trans_le hz.1.1, hz.1.2.trans_lt h₂'⟩,
    hcd ⟨h₃.trans_le hz.2.1, hz.2.2.trans_lt h₄'⟩⟩

private def aff (a b t : ℝ) : ℝ := a + t * (b - a)

private theorem aff_analytic (a b t : ℝ) : AnalyticAt ℝ (aff a b) t :=
  analyticAt_const.add (analyticAt_id.mul analyticAt_const)

private theorem aff_mem {a b : ℝ} (h : a ≤ b) : MapsTo (aff a b) (Icc 0 1) (Icc a b) := by
  intro t ht
  change a ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ b
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr h))
  linarith [mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr h)]

private theorem aff_covers {a b x : ℝ} (hx : x ∈ Icc a b) : ∃ t ∈ Icc 0 1, aff a b t = x := by
  have hc : ContinuousOn (aff a b) (Icc 0 1) := fun t _ => (aff_analytic a b t).continuousAt.continuousWithinAt
  exact intermediate_value_Icc zero_le_one hc (by simpa [aff] using hx)

theorem OpenRectangle.sides (h : OpenRectangle K) :
    ∃ s : Fin 4 → Side (closure K), frontier K ⊆ ⋃ i, (s i).trace := by
  obtain ⟨a, b, c, d, hab, hcd, he⟩ := h
  have hcl : closure K = Icc a b ×ˢ Icc c d := by
    rw [he, closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne]
  let vert (x : ℝ) (hx : x ∈ Icc a b) : Side (closure K) :=
    ⟨fun t => (x, aff c d t), fun t _ => analyticAt_const.prod (aff_analytic c d t),
      fun t ht => hcl.symm ▸ (show (x, aff c d t) ∈ Icc a b ×ˢ Icc c d from ⟨hx, aff_mem hcd.le ht⟩)⟩
  let horiz (y : ℝ) (hy : y ∈ Icc c d) : Side (closure K) :=
    ⟨fun t => (aff a b t, y), fun t _ => (aff_analytic a b t).prod analyticAt_const,
      fun t ht => hcl.symm ▸ (show (aff a b t, y) ∈ Icc a b ×ˢ Icc c d from ⟨aff_mem hab.le ht, hy⟩)⟩
  let s := ![vert a (left_mem_Icc.mpr hab.le), vert b (right_mem_Icc.mpr hab.le),
    horiz c (left_mem_Icc.mpr hcd.le), horiz d (right_mem_Icc.mpr hcd.le)]
  refine ⟨s, ?_⟩
  rintro ⟨x,y⟩ hxy
  have hp : (x, y) ∈ Icc a b ×ˢ Icc c d := hcl ▸ hxy.1
  obtain ⟨u, hu, hu'⟩ := aff_covers hp.1
  obtain ⟨v, hv, hv'⟩ := aff_covers hp.2
  rcases hp.1.1.eq_or_lt with ha | ha
  · exact mem_iUnion_of_mem 0 ⟨v, hv, Prod.ext ha hv'⟩
  rcases hp.1.2.eq_or_lt with hb | hb
  · exact mem_iUnion_of_mem 1 ⟨v, hv, Prod.ext hb.symm hv'⟩
  rcases hp.2.1.eq_or_lt with hc | hc
  · exact mem_iUnion_of_mem 2 ⟨u, hu, Prod.ext hu' hc⟩
  rcases hp.2.2.eq_or_lt with hd | hd
  · exact mem_iUnion_of_mem 3 ⟨u, hu, Prod.ext hu' hd.symm⟩
  have hi : (x, y) ∈ interior K := by
    rw [he, (isOpen_Ioo.prod isOpen_Ioo).interior_eq]
    exact ⟨⟨ha, hb⟩, hc, hd⟩
  exact (hxy.2 hi).elim

theorem LiftData.side_cover (A : LiftData T V C) (hK : OpenRectangle A.K)
    (hm : MapsTo A.π (closure A.K) U) :
    ∃ s : Fin 4 → Side U, frontier C ⊆ {0} ∪ ⋃ i, (s i).trace := by
  obtain ⟨s, hs⟩ := hK.sides
  let t (i : Fin 4) : Side U := ⟨A.π ∘ (s i).curve,
    fun q hq => (A.proj _ ((s i).into hq)).comp ((s i).analytic q hq), hm.comp (s i).into⟩
  refine ⟨t, fun z hz => ?_⟩
  rcases A.frontier_subset hz with h | ⟨w, hw, rfl⟩
  · exact .inl h
  obtain ⟨i, u, hu, he⟩ := mem_iUnion.mp (hs hw)
  exact .inr (mem_iUnion_of_mem i ⟨u, hu, congrArg A.π he⟩)

/-- Any excursion outside the smaller set produces an intermediate
point in the larger passage relation. If such an excursion and a
confined passage both exist, uniqueness gives a loop through the
exterior point. -/
theorem restrict_iff {x y : Plane} (ha : AnalyticOnNhd ℝ V U) (hs : K ⊆ U)
    (hn : ∀ z, Runs V U z z → z ∈ K) :
    Runs V K x y ↔ x ∈ K ∧ y ∈ K ∧ Runs V U x y ∧
      ∀ z, Runs V U x z → Runs V U z y → z ∈ K := by
  constructor
  · intro h
    refine ⟨h.start, h.stop, Cone.runs_mono h hs, ?_⟩
    rintro z ⟨b, v, hb, hv₀, hv₁, hv⟩ hzy
    obtain ⟨a, u, ha', hu₀, hu₁, hu⟩ := h
    have he {t} (ht : 0 ≤ t) (hta : t ≤ a) (htb : t ≤ b) : u t = v t := by
      let F := fun w : ℝ × Plane => V w.2
      have h₁ (s) (hs' : s ∈ Icc 0 t) : GermFlow.Solution F 0 u s := by
        obtain ⟨hd, hm⟩ := hu s (Icc_subset_Icc_right hta hs')
        exact ⟨hd, (ha _ (hs hm)).comp_of_eq analyticAt_snd rfl⟩
      have h₂ (s) (hs' : s ∈ Icc 0 t) : GermFlow.Solution F 0 v s := by
        obtain ⟨hd, hm⟩ := hv s (Icc_subset_Icc_right htb hs')
        exact ⟨hd, (ha _ hm).comp_of_eq analyticAt_snd rfl⟩
      exact GermFlow.Solution.unique h₁ h₂ (hu₀.trans hv₀.symm) (right_mem_Icc.mpr ht)
    rcases le_or_gt b a with hle | hlt
    · rw [← hv₁, ← he hb.le hle le_rfl]
      exact (hu b ⟨hb.le, hle⟩).2
    have hyz := Cone.subarc hlt (fun t ht => hv t (Icc_subset_Icc_left ha'.le ht))
    rw [← he ha'.le le_rfl hlt.le, hu₁, hv₁] at hyz
    exact hn z (hzy.trans hyz)
  rintro ⟨hx, hy, ⟨a, u, hp, hu₀, hu₁, hu⟩, hn'⟩
  refine ⟨a, u, hp, hu₀, hu₁, fun t ht => ⟨(hu t ht).1, ?_⟩⟩
  rcases ht.1.eq_or_lt with rfl | h₁
  · rwa [hu₀]
  rcases ht.2.eq_or_lt with rfl | h₂
  · rwa [hu₁]
  apply hn'
  · rw [← hu₀]
    exact Cone.subarc h₁ (fun s hs' => hu s (Icc_subset_Icc_right h₂.le hs'))
  rw [← hu₁]
  exact Cone.subarc h₂ (fun s hs' => hu s (Icc_subset_Icc_left h₁.le hs'))

theorem restrict_definable (ha : AnalyticOnNhd ℝ V U) (hs : K ⊆ U)
    (hn : ∀ z, Runs V U z z → z ∈ K) (hk : Definable T K)
    (hr : Definable T (Transport.runSet V U)) : Definable T (Transport.runSet V K) := by
  let k := DefMap.var (T := T) (X := Plane × Plane)
  let j := DefMap.var (T := T) (X := (Plane × Plane) × Plane)
  have he : Transport.runSet V K = {w : Plane × Plane | w.1 ∈ K ∧ w.2 ∈ K ∧
      Runs V U w.1 w.2 ∧ ∀ z, Runs V U w.1 z → Runs V U z w.2 → z ∈ K} :=
    Set.ext fun _ => restrict_iff ha hs hn
  rw [he]
  exact (k.fst.test hk).inter ((k.snd.test hk).inter (hr.inter
    (((j.fst.fst.pair j.snd).test hr).imp (((j.snd.pair j.fst.snd).test hr).imp (j.snd.test hk))).every))

/-- A single neighborhood works for every chart restriction that
contains the center. -/
theorem local_passages (hs : Supply T) {Y : Plane → Plane}
    (hY : (AnalyticAt ℝ Y 0 ∧ Y 0 ≠ 0) ∨ Transport.Elementary Y) :
    ∃ U ∈ 𝓝 (0 : Plane), AnalyticOnNhd ℝ Y U ∧ ∀ K, 0 ∈ K → K ⊆ U → Definable T K →
      Definable T (Transport.runSet Y K) := by
  rcases hY with ⟨ha, hn⟩ | hY
  · obtain ⟨U, ho, hz, hu, _, hr⟩ := Transport.regular_firstHit (T := T) ha hn ha.eventually_analyticAt
    exact ⟨U, ho.mem_nhds hz, fun _ hx => hu hx, fun K _ hK hd => (hr K hK hd).1⟩
  obtain ⟨ha, hL, W, hW, hn⟩ := Transport.elementary_local hs hY
  obtain ⟨U, ho, hz, hu, _, hr⟩ := hL _ (Filter.inter_mem hW ha.eventually_analyticAt)
  have hA : AnalyticOnNhd ℝ Y U := fun _ hx => (hu hx).2
  refine ⟨U, ho.mem_nhds hz, hA, fun _ h₀ hk hd => restrict_definable hA hk ?_ hd hr⟩
  intro z hloop
  rwa [hn z (Cone.runs_mono hloop (fun _ hx => (hu hx).1))]

theorem rectangles (hs : Supply T) {Y : Plane → Plane}
    (hY : (AnalyticAt ℝ Y 0 ∧ Y 0 ≠ 0) ∨ Transport.Elementary Y) {W : Set Plane}
    (hw : W ∈ 𝓝 0) : ∃ K : Set Plane, OpenRectangle K ∧ 0 ∈ K ∧ closure K ⊆ W ∧
      Definable T (Transport.runSet Y K) := by
  obtain ⟨U, hU, _, hr⟩ := local_passages hs hY
  obtain ⟨K, hK, hz, hsub⟩ := exists_rectangle (Filter.inter_mem hw hU)
  exact ⟨K, hK, hz, hsub.trans inter_subset_left,
    hr _ hz (subset_closure.trans (hsub.trans inter_subset_right)) hK.definable⟩

end DulacOmin.Resolution
