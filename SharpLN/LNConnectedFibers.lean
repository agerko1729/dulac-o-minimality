module

public import SharpLN.GraphMargins
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Connected complex fibers and a continuous real section

The positive radius segment meets every concentric sphere in
an annulus. A disc also meets the zero section.
-/

namespace SharpLN.LN

open Set Metric

set_option autoImplicit false

noncomputable section

variable {n c k : ℕ} {C : Cell n}

theorem preconnected_section {α : Type*} [TopologicalSpace α] {S T : Set α}
    (hs : IsPreconnected S) (hst : S ⊆ T)
    (h : ∀ z ∈ T, ∃ U ⊆ T, z ∈ U ∧ (S ∩ U).Nonempty ∧ IsPreconnected U) :
    IsPreconnected T := by
  by_cases hne : T.Nonempty
  · obtain ⟨z,hz⟩ := hne
    obtain ⟨_,_,_,⟨x,hx,_⟩,_⟩ := h z hz
    apply isPreconnected_of_forall x
    intro y hy
    obtain ⟨u,hu,hyu,hi,hc⟩ := h y hy
    exact ⟨S ∪ u, union_subset hst hu, Or.inl hx, Or.inr hyu, .union' hi hs hc⟩
  rw [not_nonempty_iff_eq_empty.mp hne]
  exact isPreconnected_empty

private theorem annular {a b : ℝ} (ha : 0 ≤ a) :
    IsPreconnected {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b} := by
  refine preconnected_section (isPreconnected_Ioo.image Complex.ofReal
    Complex.continuous_ofReal.continuousOn : IsPreconnected (Complex.ofReal '' Ioo a b)) ?_ ?_
  · rintro _ ⟨t,ht,rfl⟩
    simpa [abs_of_nonneg (ha.trans ht.1.le)] using ht
  intro z hz
  refine ⟨sphere 0 ‖z‖,?_,by simp,⟨(‖z‖ : ℂ),⟨_,hz,rfl⟩,by simp⟩,?_⟩
  · intro w hw
    have h : ‖w‖ = ‖z‖ := by simpa using hw
    simpa [h] using hz
  exact isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _

namespace Fiber

theorem preconnected (F : Fiber n) (z : Space n) : IsPreconnected {t | F.contains z t} := by
  cases F with
  | point => exact isPreconnected_singleton
  | disc r =>
    have he : {t : ℂ | ‖t‖ < ‖r‖} = ball 0 ‖r‖ := by ext; simp
    change IsPreconnected {t : ℂ | ‖t‖ < ‖r‖}
    rw [he]
    exact (convex_ball _ _).isPreconnected
  | punctured r => simpa [contains] using annular (b := ‖r z‖) le_rfl
  | annulus l r => exact annular (norm_nonneg _)

def midpoint (F : Fiber n) (z : Space n) : ℝ :=
  match F with
  | .point | .disc _ => 0
  | .punctured r => ‖r z‖ / 2
  | .annulus l r => (‖l z‖ + ‖r z‖) / 2

theorem midpoint_continuous {F : Fiber n} (h : F.budget C c k) :
    ContinuousOn F.midpoint C.domain := by
  cases F with
  | point => exact continuousOn_const
  | disc r => exact continuousOn_const
  | punctured r => exact (FunctionBudget.continuousOn h).norm.div_const _
  | annulus l r =>
    obtain ⟨_,_,hl,hr,_⟩ := h
    exact (hl.continuousOn.norm.add hr.continuousOn.norm).div_const _

theorem midpoint_mem (F : Fiber n) (z : Space n) (h : F.orderedAt z) :
    F.contains z (F.midpoint z) ∧ F.positive (F.midpoint z) := by
  cases F with
  | point => simp [midpoint,contains,positive]
  | disc r => simpa [midpoint,contains,positive,orderedAt] using h
  | punctured r =>
    have hp : 0 < ‖r z‖ := norm_pos_iff.mpr h
    have hq := half_pos hp
    exact ⟨⟨Complex.ofReal_ne_zero.mpr hq.ne', by
      simpa only [midpoint,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq] using half_lt_self hp⟩,hq⟩
  | annulus l r =>
    have hp : 0 < (‖l z‖+‖r z‖)/2 := by linarith [h.1,h.2]
    simp only [midpoint,contains,positive,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact ⟨⟨by linarith [h.2],by linarith [h.2]⟩,hp⟩

end Fiber

theorem Cell.realDomain_nonempty (h : C.budget k) : C.realDomain.Nonempty := by
  induction C generalizing k with
  | nil => exact ⟨0,mem_univ _⟩
  | snoc C F ih =>
    obtain ⟨ho,_,_,hb,_,_⟩ := h
    obtain ⟨x,hx⟩ := ih hb
    have hm := F.midpoint_mem _ (ho _ (real_mem_domain C hx))
    refine ⟨Fin.snoc x (F.midpoint (liftReal x)),?_⟩
    simp only [Cell.realDomain,mem_ofPred_eq,Fin.init_snoc,Fin.snoc_last]
    exact ⟨hx,hm⟩

private theorem continuousOn_snoc {α : Type*} [TopologicalSpace α] {s : Set α}
    {f : α → Space n} {g : α → ℂ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => (Fin.snoc (f x) (g x) : Space (n+1))) s := by
  apply continuousOn_pi.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using hg
  simpa using continuousOn_pi.mp hf j

theorem Cell.domain_preconnected (h : C.budget k) : IsPreconnected C.domain := by
  induction C generalizing k with
  | nil => exact isPreconnected_univ
  | @snoc n C F ih =>
    obtain ⟨ho,_,_,hb,hf,_⟩ := h
    let u := fun z => (Fin.snoc z (F.midpoint z : ℂ) : Space (n+1))
    have hc : ContinuousOn u C.domain := continuousOn_snoc continuousOn_id
      (Complex.continuous_ofReal.comp_continuousOn (Fiber.midpoint_continuous hf))
    have hs {x t} (hx : x ∈ C.domain) (ht : F.contains x t) :
        Fin.snoc x t ∈ (C.snoc F).domain := by
      simp only [Cell.domain,mem_ofPred_eq,Fin.init_snoc,Fin.snoc_last]
      exact ⟨hx,ht⟩
    refine preconnected_section ((ih hb).image u hc) ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact hs hx (F.midpoint_mem x (ho x hx)).1
    intro z hz
    let x := Fin.init z
    let v := fun t => (Fin.snoc x t : Space (n+1))
    let R := {t | F.contains x t}
    have hx : x ∈ C.domain := hz.1
    have hr := (F.midpoint_mem x (ho x hx)).1
    refine ⟨v '' R,?_,⟨_,hz.2,Fin.snoc_init_self z⟩,
      ⟨u x,⟨x,hx,rfl⟩,⟨_,hr,rfl⟩⟩,(F.preconnected _).image v ?_⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact hs hx ht
    exact continuousOn_snoc continuousOn_const continuousOn_id

end

end SharpLN.LN
