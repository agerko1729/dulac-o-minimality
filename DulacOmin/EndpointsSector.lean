module

public import DulacOmin.EndpointsShorten

@[expose] public section

/-!
# The topological data for a one-sided transition germ

Only coordinate monotonicity in the quadrant of a saddle is used.
The chart need not be definable or differentiable. The bounding
half-trajectories are specified by disjoint finite arcs reaching
arbitrarily near the singularity, with the outgoing arc read backward.
-/

noncomputable section
open Set Filter Topology Dulac
namespace DulacOmin.Transport

def Approaching (X : Plane → Plane) (o p q : Plane) : Prop :=
  ∀ U ∈ 𝓝 o, ∃ a b x y γ η, Arc X p x a γ ∧ Arc (-X) q y b η ∧
    x ∈ U ∧ y ∈ U ∧ y ≠ o ∧ Disjoint (γ '' Icc 0 a) (η '' Icc 0 b)

def quadrant : Set Plane := Icc 0 1 ×ˢ Icc 0 1

def OrderedArc (κ : Plane → Plane) (γ : ℝ → Plane) (t : ℝ) : Prop :=
  ∃ h : ℝ → Plane, (∀ s ∈ Icc 0 t, h s ∈ quadrant ∧ κ (h s) = γ s) ∧
    MonotoneOn (fun s => (h s).1) (Icc 0 t) ∧ AntitoneOn (fun s => (h s).2) (Icc 0 t)

def SectorGerm (X : Plane → Plane) (o : Plane) (i j : ℝ → Plane) (f : ℝ → ℝ) : Prop :=
  ∃ κ : Plane → Plane, ContinuousOn κ quadrant ∧ InjOn κ quadrant ∧ κ 0 = o ∧
    ∃ J ∈ 𝓝 (0:ℝ), InjOn j J ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ t γ, Arc X (i u) (j (f u)) t γ ∧
      (∀ s ∈ Ioo 0 t, γ s ∉ j '' J) ∧ OrderedArc κ γ t

/-- Arcs between sufficiently close visits to the corner stay near it. -/
def LocalizedGerm (X : Plane → Plane) (o : Plane) (i j : ℝ → Plane) (f : ℝ → ℝ) : Prop :=
  ∃ J ∈ 𝓝 (0:ℝ), InjOn j J ∧ ∀ U ∈ 𝓝 o, ∃ V ∈ 𝓝 o, ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ t γ,
    Arc X (i u) (j (f u)) t γ ∧ (∀ s ∈ Ioo 0 t, γ s ∉ j '' J) ∧
    ∀ a b, 0 ≤ a → b ≤ t → γ a ∈ V → γ b ∈ V → MapsTo γ (Icc a b) U

variable {κ : Plane → Plane} {U : Set Plane} {o : Plane}

private theorem corner (hc : ContinuousOn κ quadrant) (hi : InjOn κ quadrant) (h₀ : κ 0 = o)
    (hu : U ∈ 𝓝 o) :
    ∃ V ∈ 𝓝 o, ∀ x ∈ quadrant, ∀ y ∈ quadrant, κ x ∈ V → κ y ∈ V →
      ∀ z ∈ quadrant, z.1 ≤ y.1 → z.2 ≤ x.2 → κ z ∈ U := by
  have hz : (0 : Plane) ∈ quadrant := ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩
  obtain ⟨W,hw,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hc 0 hz (h₀.symm ▸ hu))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hw
  let D := quadrant \ Metric.ball 0 r
  have hD : IsCompact D := (isCompact_Icc.prod isCompact_Icc).diff Metric.isOpen_ball
  have hK := (hD.image_of_continuousOn (hc.mono sdiff_subset)).isClosed
  have h₁ : o ∉ κ '' D := by
    rintro ⟨z,⟨h,h'⟩,he⟩
    have he' := hi h hz (he.trans h₀.symm)
    exact h' (he'.symm ▸ Metric.mem_ball_self hr)
  refine ⟨(κ '' D)ᶜ,hK.isOpen_compl.mem_nhds h₁,fun x hx y hy h₁ h₂ z h hz₁ hz₂ => ?_⟩
  have hbound (v : Plane) (hv : v ∈ quadrant) :
      v ∈ Metric.ball 0 r ↔ v.1 < r ∧ v.2 < r := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    simp [abs_of_nonneg hv.1.1,abs_of_nonneg hv.2.1]
  have hb' {v} (hv : v ∈ quadrant) (he : κ v ∉ κ '' D) : v ∈ Metric.ball 0 r := by
    by_contra hn
    exact he ⟨v,⟨hv,hn⟩,rfl⟩
  exact hs ⟨hb ((hbound z h).mpr ⟨hz₁.trans_lt ((hbound y hy).mp (hb' hy h₂)).1,
    hz₂.trans_lt ((hbound x hx).mp (hb' hx h₁)).2⟩),h⟩

theorem SectorGerm.localized {X : Plane → Plane} {i j : ℝ → Plane} {f : ℝ → ℝ}
    (h : SectorGerm X o i j f) : LocalizedGerm X o i j f := by
  obtain ⟨κ,hc,hi,h₀,J,hJ,hj,h⟩ := h
  refine ⟨J,hJ,hj,fun U hu => ?_⟩
  obtain ⟨V,hv,hs⟩ := corner hc hi h₀ hu
  refine ⟨V,hv,?_⟩
  filter_upwards [h] with u hu
  obtain ⟨t,γ,hr,hf,k,hk,hm,hn⟩ := hu
  refine ⟨t,γ,hr,hf,fun a b ha hb h₁ h₂ v hv => ?_⟩
  have ha' : a ∈ Icc 0 t := ⟨ha,(hv.1.trans hv.2).trans hb⟩
  have hb' : b ∈ Icc 0 t := ⟨(ha.trans hv.1).trans hv.2,hb⟩
  have hv' : v ∈ Icc 0 t := ⟨ha.trans hv.1,hv.2.trans hb⟩
  rw [← (hk a ha').2] at h₁
  rw [← (hk b hb').2] at h₂
  rw [← (hk v hv').2]
  exact hs _ (hk a ha').1 _ (hk b hb').1 h₁ h₂ _ (hk v hv').1 (hm hv' hb' hv.2) (hn ha' hv' hv.1)

end DulacOmin.Transport
