module

public import PeriodStokes.Germs

@[expose] public section

/-!
# Exterior differentiation of restricted forms
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Forms

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles SharpPeriods.Stokes Set Filter

open scoped Topology

variable {m n : ℕ}

abbrev Field (n m : ℕ) := RealSpace m → Form n m ℂ

def Same (S : Set (RealSpace m)) (ω η : Field n m) : Prop :=
  ∀ (k : ℕ) (g : RealSpace k → RealSpace m) x, ContDiffAt ℝ ⊤ g x →
    (∀ᶠ y in 𝓝 x, g y ∈ S) → pullback g ω x = pullback g η x

variable {S U : Set (RealSpace m)} {ω η θ : Field n m}

namespace Same

theorem mono (h : Same U ω η) (hu : S ⊆ U) : Same S ω η :=
  fun k g x hx hy => h k g x hx (hy.mono fun _ hz => hu hz)

theorem symm (h : Same S ω η) : Same S η ω := fun k g x hx hy => (h k g x hx hy).symm

theorem trans (h : Same S ω η) (h' : Same S η θ) : Same S ω θ :=
  fun k g x hx hy => (h k g x hx hy).trans (h' k g x hx hy)

theorem of_eqOn (h : EqOn ω η S) : Same S ω η := by
  intro k g x _ hy
  unfold pullback
  rw [h hy.self_of_nhds]

theorem agrees (h : Same S ω η) : Agrees S ω η :=
  fun g x hx hy => congrArg (fun w : Form n n ℂ => w (Cycles.frame n)) (h _ g x hx hy)

theorem exterior (h : Same S ω η) (hf : ∀ x ∈ S, DifferentiableAt ℝ ω x)
    (hh : ∀ x ∈ S, DifferentiableAt ℝ η x) : Same S (extDeriv ω) (extDeriv η) := by
  intro k g x hx hy
  have hq : pullback g ω =ᶠ[𝓝 x] pullback g η := by
    filter_upwards [hx.eventually (by simp),hy.eventually_nhds] with t ht ht'
    exact h k g t ht ht'
  have hy' := hy.self_of_nhds
  exact (extDeriv_pullback (hf _ hy') hx le_top).symm.trans
    (hq.extDeriv_eq.trans (extDeriv_pullback (hh _ hy') hx le_top))

end Same

end SharpPeriods.Forms
