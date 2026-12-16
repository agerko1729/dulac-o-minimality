module

public import DulacOmin.IndexTurn

@[expose] public section

/-!
# Interchanging the ends of a chord

We use a variant of the secant argument of `Dulac.Dynamics.Turning`.
For the classical chord-angle proof of the turning number theorem
see [H. Hopf, §§2 and 4](https://archive.numdam.org/item/CM_1935__2__50_0/).
Lift chord directions on the convex strip of ordered pairs of distinct
parameters. Interchanging the endpoints adds a constant to the lift.
Doing this twice identifies the constant as half the total angle of
any fixed-step chord loop. This argument allows corners.
-/

noncomputable section
open Set Function Filter Topology Dulac

namespace DulacOmin.Index

def strip : Set Plane := {p | p.1 < p.2 ∧ p.2 < p.1 + 1}

private theorem strip_convex : Convex ℝ strip := by
  let d := ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ
  have he : strip = d ⁻¹' Ioo 0 1 := by
    ext p
    change p.1 < p.2 ∧ p.2 < p.1 + 1 ↔ 0 < p.2 - p.1 ∧ p.2 - p.1 < 1
    simp [sub_lt_iff_lt_add, add_comm]
  rw [he]
  exact (convex_Ioo _ _).linear_preimage d.toLinearMap

theorem dir_neg (z : ℂ) : dir (-z) = -dir z := by simp [dir, neg_div]

theorem exp_shift (x : ℝ) : (Circle.exp (x + Real.pi) : ℂ) = -(Circle.exp x : ℂ) := by
  rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp Real.pi, Complex.exp_pi_mul_I, mul_neg_one]

def chord (f : ℝ → Plane) (p : Plane) := vec (f p.2 - f p.1)

structure Simple (f : ℝ → Plane) : Prop where
  cont : Continuous f
  per : Periodic f 1
  inj : ∀ s t, s < t → t < s+1 → f t ≠ f s

variable {f : ℝ → Plane}

theorem Simple.chord_cont (h : Simple f) : Continuous (chord f) :=
  vec.continuous.comp ((h.cont.comp continuous_snd).sub (h.cont.comp continuous_fst))

theorem Simple.chord_nz (h : Simple f) {p : Plane} (hp : p ∈ strip) : chord f p ≠ 0 :=
  fun he => h.inj _ _ hp.1 hp.2 (sub_eq_zero.mp (vec.injective (he.trans (map_zero vec).symm)))

theorem Simple.step (h : Simple f) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    Loop (fun t => chord f (t,t+u)) := by
  refine ⟨h.chord_cont.comp (continuous_id.prodMk (continuous_id.add continuous_const)),
    fun t => ?_, fun t => h.chord_nz ⟨by linarith [hu.1],by linarith [hu.2]⟩⟩
  change vec (f (t+1+u) - f (t+1)) = vec (f (t+u) - f t)
  rw [add_right_comm t 1 u, h.per, h.per]

structure Secant (f : ℝ → Plane) (F : Plane → ℝ) (c : ℝ) : Prop where
  cont : ContinuousOn F strip
  dir_eq : ∀ p ∈ strip, (Circle.exp (F p) : ℂ) = dir (chord f p)
  reverse : ∀ s t, s < t → t < s+1 → F (t,s+1) = F (s,t) + c
  nz : c ≠ 0

theorem Simple.secant (h : Simple f) : ∃ F c, Secant f F c := by
  classical
  let z : strip := ⟨(0,1/2), by norm_num [strip]⟩
  let _ := strip_convex.contractibleSpace ⟨z,z.property⟩
  have ho : IsOpen strip := (isOpen_lt continuous_fst continuous_snd).inter
    (isOpen_lt continuous_snd (continuous_fst.add continuous_const))
  let _ := ho.locallyPathConnectedSpace
  obtain ⟨θ,hc,he⟩ := angle_exists (f := fun t : strip => chord f t)
    (h.chord_cont.comp continuous_subtype_val) (fun t => h.chord_nz t.property) z
  let F (p : Plane) := if hp : p ∈ strip then θ ⟨p,hp⟩ else 0
  have hv (p : strip) : F p = θ p := by simp [F,p.property]
  have hF : ContinuousOn F strip := continuousOn_iff_continuous_domRestrict.mpr
    (hc.congr fun x => (hv x).symm)
  have hd (p) (hp : p ∈ strip) : (Circle.exp (F p) : ℂ) = dir (chord f p) := by
    rw [hv ⟨p,hp⟩]
    exact he ⟨p,hp⟩
  let R := fun p : Plane => (p.2,p.1+1)
  have hR : Continuous R := continuous_snd.prodMk (continuous_fst.add continuous_const)
  have hsub : MapsTo R strip strip := fun _ hp => ⟨hp.2,add_lt_add_left hp.1 1⟩
  have hr (p) : chord f (R p) = -chord f p := by
    change vec (f (p.1+1) - f p.2) = -vec (f p.2 - f p.1)
    rw [h.per, ← map_neg, neg_sub]
  let d := fun p : strip => F (R p) - F p
  have hcd : Continuous d :=
    continuousOn_iff_continuous_domRestrict.mp ((hF.comp hR.continuousOn hsub).sub hF)
  have he' (p : strip) : Circle.exp (d p) = Circle.exp Real.pi := by
    have hπ : Circle.exp (F (R p)) = Circle.exp (F p + Real.pi) := by
      apply Subtype.ext
      rw [hd _ (hsub p.property),hr,dir_neg,exp_shift,hd _ p.property]
    rw [show d p = F (R p) - F p from rfl,Circle.exp_sub,hπ,← Circle.exp_sub,add_sub_cancel_left]
  have hh := angle_constant hcd z fun t => (he' t).trans (he' z).symm
  refine ⟨F,d z,hF,hd,fun s t hs ht => ?_,?_⟩
  · exact sub_eq_iff_eq_add'.mp (hh ⟨(s,t),hs,ht⟩)
  intro hz
  have hz' := he' z
  rw [hz,Circle.exp_zero] at hz'
  exact Circle.exp_pi_ne_one hz'.symm

variable {F : Plane → ℝ} {c : ℝ}

theorem Secant.step (hs : Secant f F c) (hf : Simple f) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    c = (turn (fun t => chord f (t,t+u)) : ℝ) * Real.pi := by
  have hh (t : ℝ) : (t,t+u) ∈ strip := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hc : Continuous (fun t => F (t,t+u)) :=
    hs.cont.comp_continuous (continuous_id.prodMk (continuous_id.add continuous_const)) hh
  have hk := (hf.step hu).count hc (fun t => hs.dir_eq _ (hh t)) 0
  have h₁ := hs.reverse 0 u hu.1 (by simpa using hu.2)
  have h₂ := hs.reverse u 1 hu.2 (by linarith [hu.1])
  rw [zero_add] at h₁
  simp only [zero_add,add_comm 1 u] at hk
  linarith

/-- An angle with no pair of opposite directions varies by less than
half a turn on any connected parameter set. -/
theorem oscillation {A : Type} [TopologicalSpace A] {φ : A → ℝ} {S : Set A}
    (hc : ContinuousOn φ S) (hs : IsPreconnected S)
    (h : ∀ x ∈ S, ∀ y ∈ S, (Circle.exp (φ x) : ℂ) ≠ -(Circle.exp (φ y) : ℂ))
    {x y : A} (hx : x ∈ S) (hy : y ∈ S) : |φ y - φ x| < Real.pi := by
  have hh (a) (ha : a ∈ S) (b) (hb : b ∈ S) : φ b - φ a < Real.pi := by
    by_contra! he
    obtain ⟨t,ht,hφ⟩ := hs.intermediate_value ha hb hc
      (show φ a + Real.pi ∈ Icc (φ a) (φ b) from ⟨by linarith [Real.pi_pos],by linarith⟩)
    exact h t ht a ha (by rw [hφ,exp_shift])
  exact abs_lt.mpr ⟨by linarith [hh y hy x hx],hh x hx y hy⟩

end DulacOmin.Index
