module

public import PeriodGaps.Comparison

@[expose] public section

/-!
# Uniform estimates for the unordered roots of a monic polynomial
-/

namespace SharpPeriods.Alteration.Gaps

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Analytic division under an estimate away from the coordinate hyperplanes
-/

section gStar

open Circuit

variable {m : ℕ} {f : Space m → ℂ}

def Star (x : Space m) := ∀ i, x i ≠ 0

theorem Star.nonzero {x : Space m} (h : Star x) (a : Exp m) : mon a x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h i)

theorem star_near : ∀ᶠ x : Space m in 𝓝 0, ∃ᶠ y in 𝓝 x, Star y := by
  let a : Exp m := fun _ => 1
  filter_upwards [nonzero_near (mon_regular a 0).analytic (mon_nonzero a)] with x hx
  rw [frequently_iff]
  intro U hu
  by_contra! he
  apply hx
  filter_upwards [hu] with y hy
  obtain ⟨i,hi⟩ := not_forall.mp (he _ hy)
  exact mon_vanish (show a i ≠ 0 from one_ne_zero) (not_ne_iff.mp hi)

theorem extend_bound {a : Exp m} {C : ℝ} (hf : Regular f 0)
    (h : ∀ᶠ x in 𝓝 0, Star x → ‖f x‖ ≤ C*‖mon a x‖) :
    ∀ᶠ x in 𝓝 0, ‖f x‖ ≤ C*‖mon a x‖ := by
  filter_upwards [star_near,h.eventually_nhds,hf.analytic.eventually_analyticAt] with x hx hu hv
  by_contra! he
  have hh := (continuousAt_const.mul (mon_regular a x).analytic.continuousAt.norm).eventually_lt
    hv.continuousAt.norm he
  obtain ⟨y,hy,hg,ht⟩ := (hx.and_eventually (hu.and hh)).exists
  exact ht.not_ge (hg hy)

theorem divide {a : Exp m} {C : ℝ} (hf : Regular f 0)
    (h : ∀ᶠ x in 𝓝 0, Star x → ‖f x‖ ≤ C*‖mon a x‖) :
    ∃ g, Regular g 0 ∧ ∀ᶠ x in 𝓝 0, f x = mon a x*g x := by
  generalize he : degree a = j
  induction j using Nat.strong_induction_on generalizing a f with
  | h j ih =>
    by_cases hz : a = 0
    · subst a; exact ⟨f,hf,.of_forall fun _ => by simp⟩
    obtain ⟨i,b,rfl⟩ := split_exp hz
    have hn : Null (fun x => f (wipe i x)) 0 := by
      filter_upwards [(wipe_cont i).eventually (extend_bound hf h)] with x hx
      rw [mon_add,mon_single,show wipe i x i = 0 from axis_wipe i x,zero_mul,norm_zero,mul_zero] at hx
      exact norm_le_zero_iff.mp hx
    obtain ⟨u,hu,heq⟩ := hf.divide_axis i hn
    have hb : ∀ᶠ x in 𝓝 0, Star x → ‖u x‖ ≤ C*‖mon b x‖ := by
      filter_upwards [heq,h] with x hx hh hs
      have hg := hh hs
      rw [hx,mon_add,mon_single,norm_mul,norm_mul,mul_left_comm C] at hg
      exact le_of_mul_le_mul_left hg (norm_pos_iff.mpr (hs i))
    rw [degree_step] at he
    obtain ⟨g,hg,he'⟩ := ih (degree b) (by omega) hu hb rfl
    refine ⟨g,hg,?_⟩
    filter_upwards [heq,he'] with x hx hh
    rw [hx,hh,mon_add,mon_single,mul_assoc]

end gStar

/-!
## The least monomial that occurs arbitrarily close to the origin
-/

section gCatalog

open Circuit

variable {m k : ℕ} {o : Space m} {F G : Space m → ℂ → Prop}

structure Chain (o : Space m) (k : ℕ) where
  s : Finset (Exp m)
  ordered : ∀ {a b}, a ∈ s → b ∈ s → a ≤ b ∨ b ≤ a
  size : ∀ {a}, a ∈ s → degree a ≤ k ∧ Fits o a
  C : ℝ
  large : 1 ≤ C

namespace Chain

variable (L : Chain o k)

def Covers (F : Space m → ℂ → Prop) := ∀ᶠ x in 𝓝 0, Star x → ∀ z, F x z → z ≠ 0 →
  ∃ a ∈ L.s, Similar L.C z (mon a x)

def Occurs (F : Space m → ℂ → Prop) (a : Exp m) :=
  ∃ᶠ x in 𝓝 0, Star x ∧ ∃ z, F x z ∧ Similar L.C z (mon a x)

variable {L}

theorem Covers.sub (h : L.Covers F) (hg : ∀ᶠ x in 𝓝 0, ∀ z, G x z → F x z) : L.Covers G := by
  filter_upwards [h,hg] with x hx he hs z hz hn
  exact hx hs z (he z hz) hn

structure First (L : Chain o k) (F : Space m → ℂ → Prop) (a : Exp m) : Prop where
  mem : a ∈ L.s
  occurs : L.Occurs F a
  refine : ∀ᶠ x in 𝓝 0, Star x → ∀ z, F x z → z ≠ 0 →
    ∃ b ∈ L.s, a ≤ b ∧ Similar L.C z (mon b x)

theorem Covers.first (h : L.Covers F) (hn : ∃ᶠ x in 𝓝 0, Star x ∧ ∃ z, F x z ∧ z ≠ 0) :
    ∃ a, First L F a := by
  classical
  let I := {a : ↥L.s // L.Occurs F a}
  have hr : ∀ᶠ x in 𝓝 0, ∀ a : ↥L.s, Star x → ∀ z, F x z →
      Similar L.C z (mon a x) → L.Occurs F a := by
    apply eventually_all.mpr
    intro i
    by_cases hh : L.Occurs F i
    · exact .of_forall fun _ _ _ _ _ => hh
    filter_upwards [not_frequently.mp hh] with x hx hs z hz ha
    exact (hx ⟨hs,z,hz,ha⟩).elim
  have hp : ∀ᶠ x in 𝓝 0, Star x → ∀ z, F x z → z ≠ 0 → ∃ i : I, Similar L.C z (mon i.1.1 x) := by
    filter_upwards [h,hr] with x hx hr hs z hz hu
    obtain ⟨a,ha,he⟩ := hx hs z hz hu
    exact ⟨⟨⟨a,ha⟩,hr ⟨a,ha⟩ hs z hz he⟩,he⟩
  have : Nonempty I := by
    obtain ⟨x,⟨hs,z,hz,hu⟩,hx⟩ := (hn.and_eventually hp).exists
    obtain ⟨i,_⟩ := hx hs z hz hu
    exact ⟨i⟩
  obtain ⟨i,hi⟩ := least_of_total (fun i j : I => i.1.1 ≤ j.1.1)
    (fun i j => L.ordered i.1.2 j.1.2) (fun _ _ _ => le_trans)
  refine ⟨i.1.1,i.1.2,i.2,?_⟩
  filter_upwards [hp] with x hx hs z hz hu
  obtain ⟨j,hj⟩ := hx hs z hz hu
  exact ⟨j.1.1,j.1.2,hi j,hj⟩

theorem First.upper {a : Exp m} (h : First L F a) :
    ∀ᶠ x in 𝓝 0, Star x → ∀ z, F x z → ‖z‖ ≤ L.C * ‖mon a x‖ := by
  have hc := zero_le_one.trans L.large
  filter_upwards [near_small,h.refine] with x hx he hs z hz
  by_cases hu : z = 0
  · rw [hu,norm_zero]; exact mul_nonneg hc (norm_nonneg _)
  obtain ⟨b,_,hb,he⟩ := he hs z hz hu
  exact he.1.trans (mul_le_mul_of_nonneg_left (mon_anti hx hb) hc)

end Chain

end gCatalog

/-!
## Passing to a smaller cluster and separating two ordered roots
-/

section gSeveral

open Circuit

variable {m k : ℕ} {o : Space m} {F G : Space m → ℂ → Prop}

namespace Chain

variable {L : Chain o k} {a : Exp m}

def remove (L : Chain o k) (a : Exp m) : Chain o k where
  s := L.s.image (fun b => b-a)
  ordered ha hb := by
    obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    exact (L.ordered hb' hc).imp (fun h i => Nat.sub_le_sub_right (h i) _)
      (fun h i => Nat.sub_le_sub_right (h i) _)
  size ha := by
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    have h : b-a ≤ b := fun _ => Nat.sub_le ..
    exact ⟨(Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans (L.size hb).1,(L.size hb).2.mono h⟩
  C := L.C
  large := L.large

theorem First.remove (h : L.First F a) (he : ∀ᶠ x in 𝓝 0, ∀ z, G x z → F x (mon a x*z)) :
    (L.remove a).Covers G := by
  filter_upwards [h.refine,he] with x hx hh hs z hz hu
  obtain ⟨b,hb,hb',hg⟩ := hx hs _ (hh z hz) (mul_ne_zero (hs.nonzero a) hu)
  refine ⟨b-a,Finset.mem_image_of_mem _ hb,?_⟩
  rw [← add_diff hb',mon_add,mul_comm (mon a x) z,mul_comm (mon a x)] at hg
  exact hg.cancel (hs.nonzero a)

theorem separate {f : Space m → ℂ} (hf : Regular f 0) (hh : L.Covers F)
    (he : ∀ᶠ x in 𝓝 0, F x (f x)) : Null f 0 ∨ Marked o k f := by
  let G x z := z = f x
  have hg : L.Covers G := hh.sub (he.mono fun x hx z hz => hz.symm ▸ hx)
  by_cases hn : ∃ᶠ x in 𝓝 0, Star x ∧ ∃ z, G x z ∧ z ≠ 0
  swap
  · have hs : ∀ᶠ x in 𝓝 0, Star x → ‖f x‖ ≤ 0*‖mon 0 x‖ := by
      filter_upwards [not_frequently.mp hn] with x hx h
      have hf : f x = 0 := by by_contra! he; exact hx ⟨h,f x,rfl,he⟩
      simp [hf]
    exact .inl ((extend_bound hf hs).mono fun _ h => norm_le_zero_iff.mp (by simpa only [zero_mul] using h))
  obtain ⟨a,ha⟩ := hg.first hn
  obtain ⟨g,hg,heq⟩ := divide hf (ha.upper.mono fun x hx hs => hx hs (f x) rfl)
  have hu : g 0 ≠ 0 := by
    intro hz
    have ht : ∀ᶠ x in 𝓝 0, L.C * ‖g x‖ < 1 :=
      (continuousAt_const.mul hg.analytic.continuousAt.norm).eventually_lt continuousAt_const (by simp [hz])
    obtain ⟨x,⟨hs,z,rfl,hz⟩,hx,ht⟩ := (ha.occurs.and_eventually (heq.and ht)).exists
    have hc : Similar L.C (g x) 1 := by
      apply Similar.cancel _ (hs.nonzero a)
      rwa [one_mul,mul_comm (g x),← hx]
    exact ht.not_ge (by simpa using hc.2)
  exact .inr (marked (L.size ha.mem).2 (L.size ha.mem).1 hg hu heq)

end Chain

end gSeveral

/-!
## Uniform estimates for the unordered roots of a monic polynomial
-/

section gRootBound

open Clusters Polynomial Probe

variable {m r : ℕ} {c : Space m → Space r}

theorem roots_lt {v : Space r} {z : ℂ} {b : ℝ} (hb : 0 < b)
    (hc : ∀ i, ((r:ℝ)+1)*‖v i‖ ≤ b^(r-i.val)) (hz : (form v).IsRoot z) : ‖z‖ < b := by
  by_contra! he
  have hp : 0 < ‖z‖^r := pow_pos (hb.trans_le he) _
  rw [IsRoot,form_eval] at hz
  have hh : ‖z‖^r ≤ ∑ i, ‖v i * z^i.val‖ := by
    rw [← norm_pow,eq_neg_of_add_eq_zero_left hz,norm_neg]
    exact norm_sum_le ..
  have h (i : Fin r) : ((r:ℝ)+1) * ‖v i * z^i.val‖ ≤ ‖z‖^r := by
    rw [norm_mul,norm_pow,← mul_assoc]
    have h₁ := (hc i).trans (pow_le_pow_left₀ hb.le he _)
    refine (mul_le_mul_of_nonneg_right h₁ (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
    rw [← pow_add,Nat.sub_add_cancel i.isLt.le]
  have ht := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (r:ℝ)+1)
  rw [Finset.mul_sum] at ht
  have h₁ := ht.trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))
  simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul] at h₁
  linarith

theorem near_roots {b : ℝ} (h : ContinuousAt c 0) (hb : 0 < b)
    (hc : ∀ i, ((r:ℝ)+1)*‖c 0 i‖ < b^(r-i.val)) :
    ∀ᶠ x in 𝓝 0, ∀ z, (form (c x)).IsRoot z → ‖z‖ < b := by
  have h' : ∀ᶠ x in 𝓝 0, ∀ i, ((r:ℝ)+1)*‖c x i‖ < b^(r-i.val) :=
    eventually_all.mpr fun i => (continuousAt_const.mul ((continuous_apply i).continuousAt.comp h).norm).eventually_lt
      continuousAt_const (hc i)
  exact h'.mono fun _ hx _ hz => roots_lt hb (fun i => (hx i).le) hz

theorem small_roots {b : ℝ} (h : ContinuousAt c 0) (hc : c 0 = 0) (hb : 0 < b) :
    ∀ᶠ x in 𝓝 0, ∀ z, (form (c x)).IsRoot z → ‖z‖ < b :=
  near_roots h hb (fun _ => by simp only [hc,Pi.zero_apply,norm_zero,mul_zero]; exact pow_pos hb _)

theorem bounded_roots (h : ContinuousAt c 0) :
    ∃ b : ℝ, ∀ᶠ x in 𝓝 0, ∀ z, (form (c x)).IsRoot z → ‖z‖ < b := by
  have hh : ∀ᶠ b : ℝ in atTop, ∀ i, ((r:ℝ)+1)*‖c 0 i‖ < b :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  obtain ⟨b,hb,hc⟩ := ((eventually_ge_atTop 1).and hh).exists
  exact ⟨b,near_roots h (zero_lt_one.trans_le hb) fun i =>
    (hc i).trans_le (le_self_pow₀ hb (Nat.sub_pos_of_lt i.isLt).ne')⟩

def Diff (c : Space m → Space r) (x : Space m) (z : ℂ) :=
  ∃ u v, (form (c x)).IsRoot u ∧ (form (c x)).IsRoot v ∧ z = u-v

end gRootBound

end
end SharpPeriods.Alteration.Gaps
