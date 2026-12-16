module

public import DulacOmin.IndexSign

@[expose] public section

/-!
# Cutting a simple closed subarc out of a returning path

The increasing linear coordinate is allowed to depend on the point
of the plane. This ensures that when a path repeats a point, its
incoming and outgoing arcs agree on a coordinate there. A shortest
return gives a simple curve. Its extension through the additive circle
adapts the argument of Alex Gerko's `Dulac.solution_circle`.
-/

noncomputable section
open Set Function Filter Topology Dulac

namespace DulacOmin.Index

def NoLoop (V : Plane → Plane) (G : Set Plane) : Prop :=
  ∀ f, Compatible V f → range f ⊆ G → False

structure Directed (V : Plane → Plane) (G : Set Plane) (l : Plane → Plane →L[ℝ] ℝ)
    (f : ℝ → Plane) (a b : ℝ) : Prop where
  cont : ContinuousOn f (Icc a b)
  mem : MapsTo f (Icc a b) G
  pos : ∀ t ∈ Icc a b, 0 < l (f t) (V (f t))
  mono : ∀ t ∈ Icc a b, ∃ U ∈ 𝓝 t, StrictMonoOn (l (f t) ∘ f) (U ∩ Icc a b)

variable {V : Plane → Plane} {G : Set Plane} {l : Plane → Plane →L[ℝ] ℝ}
  {f g : ℝ → Plane} {a b c d : ℝ}

theorem Directed.comp (h : Directed V G l f a b) {p : ℝ → ℝ} (hc : Continuous p)
    (hm : StrictMono p) (hi : MapsTo p (Icc c d) (Icc a b)) (he : EqOn g (f ∘ p) (Icc c d)) :
    Directed V G l g c d := by
  refine ⟨(h.cont.comp hc.continuousOn hi).congr he,fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
  · rw [he ht]
    exact h.mem (hi ht)
  · rw [he ht]
    exact h.pos _ (hi ht)
  obtain ⟨U,hU,hu⟩ := h.mono _ (hi ht)
  refine ⟨p ⁻¹' U,hc.continuousAt hU,?_⟩
  intro x hx y hy hxy
  simp only [comp_apply,he ht,he hx.2,he hy.2]
  exact hu ⟨hx.1,hi hx.2⟩ ⟨hy.1,hi hy.2⟩ (hm hxy)

theorem Directed.congr (h : Directed V G l f a b) (he : EqOn g f (Icc a b)) :
    Directed V G l g a b :=
  h.comp continuous_id strictMono_id (fun _ hx => hx) he

theorem Directed.join (h : Directed V G l f a b) (k : Directed V G l f b c)
    (hab : a ≤ b) (hbc : b ≤ c) : Directed V G l f a c := by
  have hu := Icc_union_Icc_eq_Icc hab hbc
  refine ⟨?_,?_,?_,?_⟩
  · rw [← hu]
    exact h.cont.union_of_isClosed k.cont isClosed_Icc isClosed_Icc
  · rw [← hu]
    exact h.mem.union k.mem
  · rw [← hu]
    exact fun t ht => ht.elim (h.pos t) (k.pos t)
  intro t ht
  rcases lt_trichotomy t b with hh | rfl | hh
  · obtain ⟨U,hU,hm⟩ := h.mono _ ⟨ht.1,hh.le⟩
    refine ⟨U ∩ Iio b,inter_mem hU (Iio_mem_nhds hh),hm.mono ?_⟩
    exact fun _ hx => ⟨hx.1.1,hx.2.1,hx.1.2.le⟩
  · obtain ⟨U,hU,hm⟩ := h.mono _ (right_mem_Icc.mpr hab)
    obtain ⟨W,hW,hn⟩ := k.mono _ (left_mem_Icc.mpr hbc)
    refine ⟨U ∩ W,inter_mem hU hW,fun x hx y hy hxy => ?_⟩
    rcases le_or_gt y t with hy' | hy'
    · exact hm ⟨hx.1.1,hx.2.1,hxy.le.trans hy'⟩ ⟨hy.1.1,hy.2.1,hy'⟩ hxy
    rcases le_or_gt t x with hx' | hx'
    · exact hn ⟨hx.1.2,hx',hx.2.2⟩ ⟨hy.1.2,hy'.le,hy.2.2⟩ hxy
    exact (hm ⟨hx.1.1,hx.2.1,hx'.le⟩ ⟨mem_of_mem_nhds hU,hab,le_rfl⟩ hx').trans
      (hn ⟨mem_of_mem_nhds hW,le_rfl,hbc⟩ ⟨hy.1.2,hy'.le,hy.2.2⟩ hy')
  obtain ⟨U,hU,hm⟩ := k.mono _ ⟨hh.le,ht.2⟩
  refine ⟨U ∩ Ioi b,inter_mem hU (Ioi_mem_nhds hh),hm.mono ?_⟩
  exact fun _ hx => ⟨hx.1.1,hx.1.2.le,hx.2.2⟩

theorem Directed.closed (h : Directed V G l f 0 1) (he : f 0 = f 1)
    (hi : InjOn f (Ico 0 1)) : ¬NoLoop V G := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let e := AddCircle.equivIco (1 : ℝ) 0
  let F := AddCircle.liftIco (1 : ℝ) 0 f
  have hm (u : AddCircle (1 : ℝ)) : (e u).val ∈ Ico 0 1 := by simpa using (e u).property
  have hinj : Injective F := fun u v h => e.injective (Subtype.ext (hi (hm u) (hm v) h))
  let g := fun t : ℝ => F (t : AddCircle (1 : ℝ))
  have hp : Periodic g 1 := fun t => congrArg F (AddCircle.coe_add_period 1 t)
  have heq : EqOn g f (Icc 0 1) := by
    intro x hx
    rcases hx.2.lt_or_eq with ht | rfl
    · exact AddCircle.liftIco_zero_coe_apply ⟨hx.1,ht⟩
    exact hp.eq.trans ((AddCircle.liftIco_zero_coe_apply (left_mem_Ico.mpr zero_lt_one)).trans he)
  have hsg : Simple g := by
    refine ⟨(AddCircle.liftIco_zero_continuous he h.cont).comp (AddCircle.continuous_mk' 1),
      hp,fun s t hst ht he' => ?_⟩
    exact hst.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show t ∈ Ico s (s+1) from ⟨hst.le,ht⟩) ⟨le_rfl,by linarith⟩).mp (hinj he'))
  have h₀ := h.congr heq
  have h₁ : Directed V G l g (-1) 0 :=
    h₀.comp (p := fun x => x+1) (continuous_id.add continuous_const)
      (fun _ _ hh => add_lt_add_left hh _) (fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩)
      (fun t _ => (hp t).symm)
  have h₂ : Directed V G l g 1 2 :=
    h₀.comp (p := fun x => x-1) (continuous_id.sub continuous_const)
      (fun _ _ hh => sub_lt_sub_right hh _) (fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩)
      (fun t _ => (hp.sub_eq t).symm)
  have hall := (h₁.join h₀ (by norm_num) (by norm_num)).join h₂ (by norm_num) (by norm_num)
  intro hn
  refine hn g ⟨hsg,fun t ht => ?_⟩ ?_
  · have hh : Icc (-1 : ℝ) 2 ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    obtain ⟨U,hU,hu⟩ := hall.mono _ (mem_of_mem_nhds hh)
    exact ⟨l (g t),h₀.pos _ ht,U ∩ Icc (-1) 2,inter_mem hU hh,hu⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨v,hv,he'⟩ := hp.exists_mem_Ico₀ zero_lt_one t
  exact he'.symm ▸ h₀.mem (Ico_subset_Icc_self hv)

theorem Directed.close_segment (h : Directed V G l f a b) (hs : c ∈ Icc a b) (ht : d ∈ Icc a b)
    (hcd : c < d) (he : f c = f d) (hi : InjOn f (Ico c d)) : ¬NoLoop V G := by
  let p := fun t => c + (d-c)*t
  have h₀ : p 0 = c := by simp [p]
  have h₁ : p 1 = d := by simp [p]
  have hm : StrictMono p := fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (sub_pos.mpr hcd)) c
  have hp : MapsTo p (Icc 0 1) (Icc a b) := fun t h =>
    ⟨hs.1.trans (h₀ ▸ hm.monotone h.1),(h₁ ▸ hm.monotone h.2).trans ht.2⟩
  have hq : MapsTo p (Ico 0 1) (Ico c d) := fun _ ht => ⟨h₀ ▸ hm.monotone ht.1,h₁ ▸ hm ht.2⟩
  have hh := h.comp (g := f ∘ p) (show Continuous p by fun_prop) hm hp (fun _ _ => rfl)
  exact hh.closed (by simp only [comp_apply,h₀,h₁,he]) (hi.comp hm.injective.injOn hq)

/-- Local strict monotonicity excludes the diagonal from the closure
of the set of pairs of distinct times with equal image. -/
theorem Directed.inj (h : Directed V G l f a b) (hn : NoLoop V G) : InjOn f (Icc a b) := by
  let I := Icc a b
  let P := fun z : I × I => (z.1 : ℝ)
  let Q := fun z : I × I => (z.2 : ℝ)
  let S := {z : I × I | P z < Q z ∧ f (P z) = f (Q z)}
  have hP : Continuous P := continuous_subtype_val.comp continuous_fst
  have hQ : Continuous Q := continuous_subtype_val.comp continuous_snd
  have hS : IsClosed S := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro z hz
    rcases lt_trichotomy (P z) (Q z) with hlt | he | hgt
    · have hFP := h.cont.comp_continuous hP (fun x => x.1.property)
      have hFQ := h.cont.comp_continuous hQ (fun x => x.2.property)
      exact mem_of_superset ((isClosed_eq hFP hFQ).isOpen_compl.mem_nhds
        (show f (P z) ≠ f (Q z) from fun ha => hz ⟨hlt,ha⟩)) (fun _ hh hs => hh hs.2)
    · obtain ⟨U,hU,hu⟩ := h.mono (P z) z.1.property
      have hp : ∀ᶠ x in 𝓝 z, P x ∈ U := hP.continuousAt hU
      have hq : ∀ᶠ x in 𝓝 z, Q x ∈ U := hQ.continuousAt (he ▸ hU)
      filter_upwards [hp,hq] with x hx hy hxy
      exact (hu ⟨hx,x.1.property⟩ ⟨hy,x.2.property⟩ hxy.1).ne (congrArg (l (f (P z))) hxy.2)
    exact mem_of_superset ((isOpen_lt hQ hP).mem_nhds hgt) (fun _ hh hs => hh.not_gt hs.1)
  have hnull : ¬S.Nonempty := by
    intro hm
    obtain ⟨z,hz,hmin⟩ := hS.isCompact.exists_isMinOn hm (hQ.sub hP).continuousOn
    apply h.close_segment z.1.property z.2.property hz.1 hz.2 _ hn
    have hi (x y : ℝ) (hx : x ∈ Ico (P z) (Q z)) (hy : y ∈ Ico (P z) (Q z))
        (hlt : x < y) (he : f x = f y) : False := by
      have hsub : Ico (P z) (Q z) ⊆ I := Ico_subset_Icc_self.trans
        (Icc_subset_Icc z.1.property.1 z.2.property.2)
      have hs : (⟨x,hsub hx⟩,⟨y,hsub hy⟩) ∈ S := ⟨hlt,he⟩
      have hbound : Q z - P z ≤ y - x := hmin hs
      linarith [hx.1,hy.2]
    exact fun x hx y hy he => le_antisymm
      (le_of_not_gt (fun hh => hi y x hy hx hh he.symm)) (le_of_not_gt (fun hh => hi x y hx hy hh he))
  intro x hx y hy he
  rcases lt_trichotomy x y with hlt | he' | hgt
  · exact (hnull ⟨(⟨x,hx⟩,⟨y,hy⟩),hlt,he⟩).elim
  · exact he'
  exact (hnull ⟨(⟨y,hy⟩,⟨x,hx⟩),hgt,he.symm⟩).elim

end DulacOmin.Index
