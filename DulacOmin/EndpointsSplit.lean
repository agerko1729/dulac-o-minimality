module

public import DulacOmin.EndpointsChange

@[expose] public section

/-! # Joining the two sides of the invariant axis -/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface Hilbert16.Interior.Bridge

namespace DulacOmin.Transport

variable {T : Set Atom} {X : Plane → Plane} {a d : ℝ}

def flipX : Plane →L[ℝ] Plane :=
  (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] theorem flipX_apply (w : Plane) : flipX w = (-w.1,w.2) := rfl

def reflect (X : Plane → Plane) (w : Plane) : Plane := flipX (X (flipX w))

def rect (a d : ℝ) : Set Plane := {x : ℝ | |x| < a} ×ˢ {z : ℝ | |z| < d}
def axis (d : ℝ) : Set Plane := {0} ×ˢ {z : ℝ | |z| < d}

theorem rect_open (a d : ℝ) : IsOpen (rect a d) :=
  (isOpen_lt continuous_abs continuous_const).prod (isOpen_lt continuous_abs continuous_const)

theorem Chart.domain_def {U : Set Plane} (C : Chart T U) : Definable T U :=
  DefMap.domain (C.graph (fun _ _ => analyticAt_id) Code.var)

theorem reflect_set (ha : 0 < a) (hd : 0 < d)
    (h : Definable T (runSet (reflect X) (region a d))) :
    Definable T (runSet X (flipX ⁻¹' region a d)) := by
  have hs : Definable T (region a d) := Chart.domain_def ((Chart.interval ha).prod (Chart.symmInterval hd))
  refine map_runSet (f := flipX) ((DefMap.linear flipX).restrict hs (subset_univ _)) h
    (fun _ _ => flipX.differentiableAt) (fun _ _ => flipX.differentiableAt)
    (fun _ hx => ?_) (fun _ hx => hx) (fun _ _ => by simp) (fun _ _ => ?_) (fun _ _ => ?_)
  · simpa using hx
  all_goals rw [flipX.fderiv]; simp [reflect]

private def axisPair (l : ℝ) (p : Plane) : Plane × Plane :=
  ((0,p.2), (0,p.2 * Real.exp (-l*p.1)))

theorem axis_def (hd : 0 < d) {l : ℝ} (hl : 0 < l) (he : ∀ z, X (0,z) = (0,-l*z)) :
    Definable T (runSet X (axis d)) := by
  let D := Ioi (0:ℝ) ×ˢ {z : ℝ | |z| < d}
  let A : Chart T D := (Chart.ray 0).prod (Chart.symmInterval hd)
  have ha : AnalyticOnNhd ℝ (axisPair l) D := fun _ _ =>
    (analyticAt_const.prod analyticAt_snd).prod
      (analyticAt_const.prod (analyticAt_snd.mul (analyticAt_const.mul analyticAt_fst).rexp'))
  have hc : Code T D (axisPair l) :=
    ((Code.const (0:ℝ)).pair Code.second).pair
      ((Code.const (0:ℝ)).pair (Code.second.mul ((Code.const (-l)).mul Code.first).exp))
  have hv : runSet X (axis d) = axisPair l '' D := by
    ext w
    constructor
    · rintro ⟨t,γ,ht,h₀,h₁,hγ⟩
      have hz (s) (hs : s ∈ Icc 0 t) : γ s = (0, (γ s).2) :=
        Prod.ext (hγ s hs).2.1 rfl
      have h : (γ t).2 = (γ 0).2 * Real.exp (-l*t) := by
        apply exp_end (x := fun s => (γ s).2) ht
        intro s hs
        have hd' := (hγ s hs).1
        rw [hz s hs, he] at hd'
        simpa using hd'.hasFDerivAt.snd.hasDerivAt
      refine ⟨(t,(γ 0).2), ⟨ht, (hγ 0 (left_mem_Icc.mpr ht.le)).2.2⟩, ?_⟩
      apply Prod.ext
      · exact (hz 0 (left_mem_Icc.mpr ht.le)).symm.trans h₀
      change (0, (γ 0).2 * Real.exp (-l*t)) = w.2
      rw [← h, ← hz t (right_mem_Icc.mpr ht.le), h₁]
    rintro ⟨⟨t,z⟩, ⟨ht,hz⟩, rfl⟩
    refine ⟨t, fun s => (0,z * Real.exp (-l*s)), ht, by simp [axisPair], rfl, fun s hs => ?_⟩
    rw [he]
    refine ⟨(hasDerivAt_const s (0:ℝ)).prodMk
      ((((hasDerivAt_id' s).const_mul (-l)).exp.const_mul z).congr_deriv (by ring)), rfl, ?_⟩
    change |z * Real.exp (-l*s)| < d
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) hs.1))).trans_lt hz
  rw [hv]
  exact DefMap.image (A.graph ha hc)

/-- A solution of a scalar autonomous equation through an equilibrium is
constant in both time directions. -/
theorem zeros {f x : ℝ → ℝ} (hf : ∀ y, AnalyticAt ℝ f y) (h₀ : f 0 = 0)
    {t s : ℝ} (hs : s ∈ Icc 0 t) (hz : x s = 0)
    (hd : ∀ u ∈ Icc 0 t, HasDerivAt x (f (x u)) u) : ∀ u ∈ Icc 0 t, x u = 0 := by
  have h {v y : ℝ → ℝ} (hv : ∀ z, AnalyticAt ℝ v z) (h₀ : v 0 = 0) {a b : ℝ}
      (hy : y a = 0) (hd : ∀ u ∈ Icc a b, HasDerivAt y (v (y u)) u) :
      ∀ u ∈ Icc a b, y u = 0 := by
    let F := fun z : ℝ × ℝ => v z.2
    have ha (z : ℝ) : AnalyticAt ℝ F (0,z) := (hv _).comp analyticAt_snd
    have h₁ (u) (hu : u ∈ Icc a b) : GermFlow.Solution F 0 y u := ⟨hd u hu, ha _⟩
    have h₂ (u) (_ : u ∈ Icc a b) : GermFlow.Solution F 0 (fun _ => 0) u :=
      ⟨by simpa [F, h₀] using hasDerivAt_const u (0:ℝ), ha _⟩
    exact fun _ hu => GermFlow.Solution.unique h₁ h₂ hy hu
  intro u hu
  rcases le_total s u with hl | hl
  · exact h hf h₀ hz (fun v hv => hd v ⟨hs.1.trans hv.1, hv.2⟩) u ⟨hl, hu.2⟩
  have h' := h (y := fun v => x (-v)) (a := -s) (b := 0) (fun z => (hf z).neg)
    (by simp [h₀]) (by simpa) (fun v hv => by
      have he := hd (-v) ⟨neg_nonneg.mpr hv.2, (neg_le.mp hv.1).trans hs.2⟩
      simpa [Function.comp_def] using he.comp v (hasDerivAt_id' v).neg)
  simpa using h' (-u) ⟨neg_le_neg hl, neg_nonpos.mpr hu.1⟩

theorem split (ha : 0 < a) {f : ℝ → ℝ} (hf : ∀ x, AnalyticAt ℝ f x) (hz : f 0 = 0)
    (he : ∀ p, (X p).1 = f p.1) :
    runSet X (rect a d) =
      runSet X (region a d) ∪ runSet X (flipX ⁻¹' region a d) ∪ runSet X (axis d) := by
  have mono {U V : Set Plane} (hs : U ⊆ V) : runSet X U ⊆ runSet X V := by
    rintro w ⟨t,γ,ht,h₀,h₁,hd⟩
    exact ⟨t,γ,ht,h₀,h₁,fun s h => ⟨(hd s h).1, hs (hd s h).2⟩⟩
  apply Subset.antisymm
  · rintro w ⟨t,γ,ht,h₀,h₁,hd⟩
    let x := fun s => (γ s).1
    have hx (s) (hs : s ∈ Icc 0 t) : HasDerivAt x (f (x s)) s := by
      simpa [x, he] using (hd s hs).1.hasFDerivAt.fst.hasDerivAt
    have h (U : Set Plane) (hu : ∀ s ∈ Icc 0 t, γ s ∈ U) : w ∈ runSet X U :=
      ⟨t,γ,ht,h₀,h₁,fun s hs => ⟨(hd s hs).1, hu s hs⟩⟩
    by_cases hzero : ∃ s ∈ Icc 0 t, x s = 0
    · obtain ⟨s,hs,hz'⟩ := hzero
      right; exact h _ fun v hv => ⟨zeros hf hz hs hz' hx v hv, (hd v hv).2.2⟩
    have hc : ContinuousOn x (Icc 0 t) := fun _ hs => (hx _ hs).continuousAt.continuousWithinAt
    have hn : ¬(0:ℝ) ∈ x '' Icc 0 t := hzero
    have ho := (isPreconnected_Icc.image x hc).ordConnected
    have hi := mem_image_of_mem x (left_mem_Icc.mpr ht.le)
    left
    by_cases hp : 0 < x 0
    · left
      apply h
      intro s hs
      have hp' : 0 < x s := lt_of_not_ge (fun hh => hn (ho.out (mem_image_of_mem x hs) hi ⟨hh,hp.le⟩))
      exact ⟨⟨hp', (le_abs_self _).trans_lt (hd s hs).2.1⟩, (hd s hs).2.2⟩
    right
    apply h
    intro s hs
    have hp' : x s < 0 := lt_of_not_ge
      (fun hh => hn (ho.out hi (mem_image_of_mem x hs) ⟨le_of_not_gt hp,hh⟩))
    exact ⟨⟨neg_pos.mpr hp', (neg_le_abs _).trans_lt (hd s hs).2.1⟩, (hd s hs).2.2⟩
  refine union_subset (union_subset (mono ?_) (mono ?_)) (mono ?_)
  · exact fun _ hx => ⟨by simpa [abs_of_pos hx.1.1] using hx.1.2, hx.2⟩
  · intro w hw
    change (0 < -w.1 ∧ -w.1 < a) ∧ |w.2| < d at hw
    exact ⟨by simpa [abs_of_neg (neg_pos.mp hw.1.1)] using hw.1.2, hw.2⟩
  exact fun _ hx => ⟨by simpa [mem_singleton_iff.mp hx.1] using ha, hx.2⟩

def Side (T : Set Atom) (X : Plane → Plane) : Prop :=
  ∃ e > (0 : ℝ), ∀ d ∈ Ioo 0 e, ∃ b > (0 : ℝ), ∀ a ∈ Ioo 0 b,
    Definable T (runSet X (region a d))

theorem local_of_sides (h : Side T X) (h' : Side T (reflect X))
    {f : ℝ → ℝ} (hf : ∀ x, AnalyticAt ℝ f x) (hz : f 0 = 0)
    (he : ∀ p, (X p).1 = f p.1) {l : ℝ} (hl : 0 < l)
    (he' : ∀ z, X (0,z) = (0,-l*z)) : Local T X := by
  intro W hW
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨e, he₀, H⟩ := h
  obtain ⟨e', he₁, H'⟩ := h'
  obtain ⟨d, hd, hd'⟩ := exists_between (lt_min hr (lt_min he₀ he₁))
  rw [lt_min_iff, lt_min_iff] at hd'
  obtain ⟨b, hb, J⟩ := H d ⟨hd, hd'.2.1⟩
  obtain ⟨b', hb', J'⟩ := H' d ⟨hd, hd'.2.2⟩
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hr (lt_min hb hb'))
  rw [lt_min_iff, lt_min_iff] at ha'
  have hdef : Definable T (rect a d) :=
    Chart.domain_def ((Chart.symmInterval ha).prod (Chart.symmInterval hd))
  refine ⟨rect a d, rect_open a d, by simp [rect, ha, hd], ?_, hdef, ?_⟩
  · intro w hw
    exact hs (mem_ball_zero_iff.mpr (max_lt (hw.1.trans ha'.1) (hw.2.trans hd'.1)))
  rw [split ha hf hz he]
  exact ((J a ⟨ha,ha'.2.1⟩).union (reflect_set ha hd (J' a ⟨ha,ha'.2.2⟩))).union
    (axis_def hd hl he')

end DulacOmin.Transport
