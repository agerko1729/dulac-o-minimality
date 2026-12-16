module

public import Dulac.Dynamics.Turning

@[expose] public section

/-!
# Winding numbers via continuous real angles

The angular lift construction adapts `lift_periodic_angles` in
Alex Gerko's [Dulac library](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Dulac/Dynamics/Turning.lean).
Here we retain the possibly nonzero increment of an angle over a full
period. The period convention is one and the orientation of the plane
is the standard complex orientation.
-/

noncomputable section

open Set Function Dulac

namespace DulacOmin.Index

def vec : Plane ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

def dir (z : ℂ) := z / ‖z‖

structure Loop (f : ℝ → ℂ) : Prop where
  cont : Continuous f
  per : Periodic f 1
  nz : ∀ t, f t ≠ 0

def angle {A : Type} (θ : A → ℝ) (f : A → ℂ) : Prop :=
  ∀ t, (Circle.exp (θ t) : ℂ) = dir (f t)

def Increment (f : ℝ → ℂ) (n : ℤ) : Prop :=
  ∃ θ, Continuous θ ∧ angle θ f ∧ ∀ t, θ (t+1) = θ t + (n : ℝ) * (2 * Real.pi)

/-- Only values on nonvanishing continuous loops are used. -/
def turn (f : ℝ → ℂ) : ℤ := by
  classical
  exact if h : ∃ n, Increment f n then h.choose else 0

theorem angle_exists {A : Type} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {f : A → ℂ} (hc : Continuous f) (hn : ∀ t, f t ≠ 0) (x : A) :
    ∃ θ, Continuous θ ∧ angle θ f := by
  let F := fun t => unitDirection (f t) (hn t)
  obtain ⟨a, ha⟩ := Circle.exp_surjective (F x)
  obtain ⟨g, ⟨_, hg⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨F, continuous_unitDirection hc hn⟩ x a ha
  exact ⟨g, g.continuous, fun t => congrArg Subtype.val (congrFun hg t)⟩

theorem angle_constant {A : Type} [TopologicalSpace A] [PreconnectedSpace A] {θ : A → ℝ}
    (hc : Continuous θ) (x : A) (he : ∀ t, Circle.exp (θ t) = Circle.exp (θ x)) (y : A) :
    θ y = θ x :=
  congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq hc continuous_const (funext he) x rfl) y

variable {f g : ℝ → ℂ} {θ : ℝ → ℝ}

theorem Loop.lift (h : Loop f) : Increment f (turn f) := by
  obtain ⟨θ, hc, he⟩ := angle_exists h.cont h.nz 0
  have hp (t) : Circle.exp (θ (t+1)) = Circle.exp (θ t) :=
    Subtype.ext ((he _).trans ((congrArg dir (h.per t)).trans (he t).symm))
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (hp 0)
  have hh : ∃ n, Increment f n := by
    refine ⟨n, θ, hc, he, fun t => ?_⟩
    have hk (u) : Circle.exp (θ (u+1) - θ u) = 1 := by rw [Circle.exp_sub, hp, div_self']
    have H := angle_constant (θ := fun u => θ (u+1) - θ u)
      ((hc.comp (continuous_id.add continuous_const)).sub hc) 0 (fun u => (hk u).trans (hk 0).symm) t
    linarith
  rw [turn, dite_eq_left hh]
  exact hh.choose_spec

theorem Loop.count (hf : Loop f) (hc : Continuous θ) (he : angle θ f) (t : ℝ) :
    θ (t+1) = θ t + (turn f : ℝ) * (2 * Real.pi) := by
  obtain ⟨φ, hd, hg, hp⟩ := hf.lift
  have hh (u) : Circle.exp (θ u - φ u) = 1 := by
    rw [Circle.exp_sub, show Circle.exp (θ u) = Circle.exp (φ u) from
      Subtype.ext ((he u).trans (hg u).symm), div_self']
  have heq := angle_constant (θ := fun x => θ x - φ x) (hc.sub hd) t
    (fun x => (hh x).trans (hh t).symm) (t+1)
  linarith [hp t]

theorem Loop.turn_eq (hf : Loop f) (hc : Continuous θ) (he : angle θ f) {n : ℤ}
    (h : θ 1 = θ 0 + (n : ℝ) * (2 * Real.pi)) : turn f = n := by
  have heq := hf.count hc he 0
  rw [zero_add, h] at heq
  exact Int.cast_injective (mul_right_cancel₀ Real.two_pi_pos.ne' (add_left_cancel heq.symm))

theorem Loop.eq (hf : Loop f) (hg : Loop g) (h : ∀ t, dir (f t) ≠ -dir (g t)) :
    turn f = turn g := by
  obtain ⟨θ, hc, he, hp⟩ := hf.lift
  obtain ⟨φ, hd, hk, hq⟩ := hg.lift
  let d := fun x => θ x - φ x
  have hv (x) : Circle.exp (d x) ≠ Circle.exp Real.pi := by
    intro hs
    have ht : Circle.exp (θ x) = Circle.exp Real.pi * Circle.exp (φ x) := by
      rw [← hs, ← Circle.exp_add, show d x + φ x = θ x by simp [d]]
    have ht' := congrArg (fun z : Circle => (z : ℂ)) ht
    rw [Circle.coe_mul, he, hk, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul] at ht'
    exact h x ht'
  have hl (a b) : d b < d a + 2 * Real.pi := by
    by_contra! hh
    obtain ⟨z, hz, hez⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos Real.pi (d a)
    have hc' : Continuous d := hc.sub hd
    obtain ⟨x, hx⟩ := intermediate_value_univ a b hc' ⟨hz.1, hz.2.le.trans hh⟩
    exact hv x ((congrArg Circle.exp hx).trans hez.symm)
  have h₁ := hl 0 (0+1)
  have h₂ := hl (0+1) 0
  simp only [d, hp, hq] at h₁ h₂
  have h₃ : (turn f : ℝ) < turn g + 1 := by nlinarith [Real.pi_pos]
  have h₄ : (turn g : ℝ) < turn f + 1 := by nlinarith [Real.pi_pos]
  have h₅ : turn f < turn g + 1 := by exact_mod_cast h₃
  have h₆ : turn g < turn f + 1 := by exact_mod_cast h₄
  omega

theorem dir_mul (z w : ℂ) : dir (z*w) = dir z * dir w := by
  simp [dir, div_mul_div_comm]

theorem dir_zpow (z : ℂ) (n : ℤ) : dir (z^n) = dir z ^ n := by
  simp [dir, norm_zpow, div_zpow]

theorem Loop.mul (hf : Loop f) (hg : Loop g) : Loop (fun x => f x * g x) :=
  ⟨hf.cont.mul hg.cont, fun t => congrArg₂ (· * ·) (hf.per t) (hg.per t),
    fun t => mul_ne_zero (hf.nz t) (hg.nz t)⟩

theorem Loop.zpow (hf : Loop f) (n : ℤ) : Loop (fun x => f x ^ n) :=
  ⟨hf.cont.zpow₀ n (fun x => .inl (hf.nz x)), fun t => congrArg (· ^ n) (hf.per t),
    fun t => zpow_ne_zero n (hf.nz t)⟩

theorem turn_mul (hf : Loop f) (hg : Loop g) :
    turn (fun t => f t * g t) = turn f + turn g := by
  obtain ⟨θ, hc, he, hp⟩ := hf.lift
  obtain ⟨φ, hd, hk, hq⟩ := hg.lift
  apply (hf.mul hg).turn_eq (θ := fun t => θ t + φ t) (hc.add hd)
  · intro t
    rw [Circle.exp_add, Circle.coe_mul, he, hk, dir_mul]
  have h₁ := hp 0
  have h₂ := hq 0
  rw [zero_add] at h₁ h₂
  rw [h₁, h₂, Int.cast_add]
  ring

theorem turn_zpow (hf : Loop f) (n : ℤ) : turn (fun t => f t ^ n) = n * turn f := by
  obtain ⟨θ, hc, he, hp⟩ := hf.lift
  apply (hf.zpow n).turn_eq (θ := fun t => (n : ℝ) * θ t) (continuous_const.mul hc)
  · intro t
    rw [Circle.exp_intCast_mul, Circle.coe_zpow, he, dir_zpow]
  have h₁ := hp 0
  rw [zero_add] at h₁
  rw [h₁, Int.cast_mul]
  ring

end DulacOmin.Index
