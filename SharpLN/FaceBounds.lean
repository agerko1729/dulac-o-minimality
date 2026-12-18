module

public import SharpLN.TrackDepth
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting cone terms over realized open faces
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree.Arrangement

open Set Function Module
open scoped Topology

noncomputable section

variable {I X E : Type*} [DecidableEq I] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {age : I → ℕ} {n k F N : ℕ} {H : I → X → ℝ} {g : X → E}
  {d : Finset I → Finset I → E} {l : E →L[ℝ] ℝ} (a : Arrangement g age H d l)
  {w z : Track age H} {y : E}

include a in
theorem rays_inj (u : Word age n) {x : X} (hx : x ∈ u.closed H) : Injective (u.rays d) :=
  fun _ _ he => a.transverse _ (u.to_root H hx) _ u hx (congrArg (fderiv ℝ (a.localCuts u x hx) (g x)) he)

include a in
theorem size_le [FiniteDimensional ℝ E] (w : Track age H) : w.size ≤ finrank ℝ E := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := (w.word.rays d).toLinearMap)
    (a.rays_inj _ w.mem)

theorem same_fiber (h : w.1 = z.1) (he : a.imagePoint w = a.imagePoint z) (hx : w.x = z.x) : w = z := by
  rcases w with ⟨u,⟨⟨x,t⟩,hw⟩⟩
  rcases z with ⟨v,⟨⟨x',t'⟩,hz⟩⟩
  change u = v at h
  subst v
  change x = x' at hx
  subst x'
  change g x + u.2.rays d t = g x + u.2.rays d t' at he
  have := a.rays_inj u.2 hw.1 (add_left_cancel he)
  subst t'
  rfl

theorem in_fiber (h : a.imagePoint w = y) : y - g w.x ∈ (w.word.rays d).range := by
  refine ⟨w.t,?_⟩
  change w.word.rays d w.t = y - g w.x
  exact eq_sub_of_add_eq' h

theorem fixed_word (hb : LowerBound g age H d k N) (S : Finset (Track age H))
    (u : Index age) (hu : 0 < u.1) (hk : u.1 ≤ k)
    (ht : ∀ w ∈ S, w.1 = u ∧ w.middle ∧ a.imagePoint w = y) : S.card ≤ N := by
  have hh : MapsTo (Track.x (H := H) (age := age)) S
      {x ∈ u.2.face H | y - g x ∈ (u.2.rays d).range} := by
    intro w hw
    obtain ⟨he,hf,hp⟩ := ht _ hw
    rw [← he]
    exact ⟨hf.1,a.in_fiber hp⟩
  have hi : InjOn (Track.x (H := H) (age := age)) S := by
    intro w hw z hz he
    exact a.same_fiber ((ht _ hw).1.trans (ht _ hz).1.symm) ((ht _ hw).2.2.trans (ht _ hz).2.2.symm) he
  have he := (encard_le_encard_of_injOn hh hi).trans (hb _ hu hk u.2 y)
  simpa using he

theorem fixed_size (hb : LowerBound g age H d k N) (hn : 0 < n) (hk : n ≤ k)
    (hF : {u : Word age n | (u.face H).Nonempty}.encard ≤ F) (S : Finset (Track age H))
    (ht : ∀ w ∈ S, w.size = n ∧ w.middle ∧ a.imagePoint w = y) : S.card ≤ F*N := by
  classical
  obtain ⟨hW,hc⟩ := encard_le_coe_iff_finite_ncard_le.mp hF
  let T := hW.toFinset.image (fun u => (⟨n,u⟩ : Index age))
  have hT : T.card ≤ F := Finset.card_image_le.trans (by simpa [ncard_eq_toFinset_card _ hW] using hc)
  have hm (w : Track age H) (hw : w ∈ S) : w.1 ∈ T := by
    obtain ⟨he,hf,_⟩ := ht _ hw
    subst n
    exact Finset.mem_image.mpr ⟨w.word,hW.mem_toFinset.mpr ⟨_,hf.1⟩,rfl⟩
  rw [mul_comm F]
  apply le_trans (Finset.card_le_mul_card_image_of_maps_to hm N ?_) (Nat.mul_le_mul_left _ hT)
  intro u hu
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
  apply a.fixed_word hb _ ⟨n,v⟩ hn hk
  intro w hw
  obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
  exact ⟨he,(ht _ hw).2⟩

theorem lower_fibers [FiniteDimensional ℝ E] (hk : finrank ℝ E = k)
    (hb : LowerBound g age H d k N)
    (hF : ∀ j ≤ k, {u : Word age j | (u.face H).Nonempty}.encard ≤ F)
    (S : Finset (Track age H)) (ht : ∀ w ∈ S, 0 < w.size ∧ w.middle ∧ a.imagePoint w = y) :
    S.card ≤ (k+1)*F*N := by
  have hm (w) (_ : w ∈ S) : w.size ∈ Finset.range (k+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((a.size_le w).trans_eq hk))
  rw [mul_assoc,mul_comm (k+1),← Finset.card_range (k+1)]
  apply Finset.card_le_mul_card_image_of_maps_to hm
  intro n hn
  have hnk := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  by_cases h : 0 < n
  · apply a.fixed_size hb h hnk (hF n hnk)
    intro w hw
    obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
    exact ⟨he,(ht _ hw).2⟩
  · have he : S.filter (fun w => w.size = n) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr (fun w hw => ?_)
      have hp := (ht w hw).1
      omega
    rw [he,Finset.card_empty]
    exact Nat.zero_le _

theorem mark_zero (w : Track age H) (h : w.size = 0) : a.mark w = 1 := by
  rcases w with ⟨⟨n,u⟩,x⟩
  change n = 0 at h
  subst n
  simp [mark,weight,polarity]

theorem compare (S : Finset (Track age H)) (h : ∑ w ∈ S, a.mark w = 0) :
    (S.filter (fun w => w.size = 0)).card ≤ (S.filter (fun w => 0 < w.size)).card := by
  have hle (w : Track age H) : (if w.size = 0 then 1 else 0 : ℤ) ≤
      a.mark w + if 0 < w.size then 1 else 0 := by
    by_cases he : w.size = 0
    · simp [he,a.mark_zero w he]
    · have ha : |a.mark w| = 1 := weight_abs _ _
      have hp := (abs_le.mp ha.le).1
      simp only [ite_eq_right he,ite_eq_left (Nat.pos_of_ne_zero he)]
      omega
  have hh := Finset.sum_le_sum (s := S) (fun i _ => hle i)
  rw [Finset.sum_add_distrib,h,zero_add,← Finset.sum_filter,← Finset.sum_filter] at hh
  simpa using hh

end

end SharpLN.FiberDescent.Degree.Arrangement
