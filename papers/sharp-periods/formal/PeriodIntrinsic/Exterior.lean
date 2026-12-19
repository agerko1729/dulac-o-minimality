module

public import PeriodIntrinsic.Atlas

@[expose] public section

/-!
# Differentiating an ambient realization along the original charts
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Filter Stokes Forms

open scoped Topology

namespace Atlas

variable {a k m n : ℕ} {t : RealSpace a} {S : Set (RealSpace m)} {A : Atlas a n m}
  {η : Field n m} {i : Fin A.count}

theorem Realizes.eventual (h : A.Realizes t S η) (f : Test S k)
    (e : (A.chart i).Extension t S f.atPoint) :
    pullback f.map η =ᶠ[𝓝 f.point] pullback f.map e.ambient := by
  filter_upwards [f.smooth.eventually (by simp),f.enters.eventually_nhds,
    f.smooth.continuousAt.eventually e.holds] with y hy hS he
  let g : Test S k := ⟨f.map,y,hy,hS⟩
  obtain ⟨d,hd⟩ := he
  have hh := (h.value g (d.contains g.mem)).trans (d.value g rfl).symm
  change pullback f.map η y = pullback f.map d.ambient y at hh
  simpa only [Chart.Extension.ambient,hd] using hh

theorem Realizes.derivative (h : A.Realizes t S η) (hr : A.Regular t S) (f : Test S k)
    (hi : f.atPoint ∈ (A.chart i).patch t) :
    pullback f.map (extDeriv η) f.point = (A.chart i).derivative t f := by
  obtain ⟨e⟩ := hr.extension i _ f.mem hi
  have h₁ : extDeriv (pullback f.map η) f.point = pullback f.map (extDeriv η) f.point :=
    extDeriv_pullback ((h.smooth _ f.mem).differentiableAt one_ne_zero) f.smooth le_top
  have h₂ : extDeriv (pullback f.map e.ambient) f.point = pullback f.map (extDeriv e.ambient) f.point :=
    extDeriv_pullback (e.regular.differentiableAt one_ne_zero) f.smooth le_top
  rw [← h₁,(h.eventual f e).extDeriv_eq,h₂]
  exact e.derivative f rfl

def Closed (A : Atlas a n m) (t : RealSpace a) (S : Set (RealSpace m)) : Prop :=
  ∀ k (f : Test S k) i, f.atPoint ∈ (A.chart i).patch t → (A.chart i).derivative t f = 0

theorem Realizes.closed (h : A.Realizes t S η) (hr : A.Regular t S) (hw : A.Closed t S) :
    Same S (extDeriv η) 0 := by
  intro k g x hx hy
  let f : Test S k := ⟨g,x,hx,hy⟩
  obtain ⟨i,hi⟩ := hr.cover _ f.mem
  refine ((h.derivative hr f hi).trans (hw _ f _ hi)).trans ?_
  ext
  rfl

def boundary (n : ℕ) (B : Atlas a n.pred m) (j : Fin B.count) (t : RealSpace a)
    (f : Test S k) : Form n k ℂ :=
  pullback ((B.chart j).surface t ∘ f.map) (Stokes.primitive n (B.chart j).field) f.point

theorem Realizes.boundary {B : Atlas a n.pred m} {j : Fin B.count} {θ : Field n.pred m}
    (h : B.Realizes t S θ) (hr : B.Regular t S) (f : Test S k) (hi : f.atPoint ∈ (B.chart j).patch t) :
    pullback f.map (Stokes.primitive n θ) f.point = boundary n B j t f := by
  cases n with
  | zero => ext; rfl
  | succ n => exact h.derivative hr f hi

end Atlas

end SharpPeriods.Intrinsic
