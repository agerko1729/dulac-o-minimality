module

public import PeriodIntrinsic.Germ

@[expose] public section

/-!
# Agreeing sections on an atlas of differential forms
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Filter Stokes Forms

open scoped Topology

variable {a k m n : ℕ} {t : RealSpace a} {S : Set (RealSpace m)}

structure Atlas (a n m : ℕ) where
  count : ℕ
  chart : Fin count → Chart a n m

namespace Atlas

variable (A : Atlas a n m)

def allowed (t : RealSpace a) (S : Set (RealSpace m)) (x : RealSpace m) : Set (Form n m ℂ) :=
  {w | ∀ i, x ∈ (A.chart i).patch t → ∀ k (f : Test S k), f.atPoint = x →
    f.restrict w = (A.chart i).value t f}

theorem convex (x : RealSpace m) : Convex ℝ (A.allowed t S x) := by
  intro p hp q hq u v _ _ huv i hi k f he
  let L : Form n m ℂ →L[ℝ] Form n k ℂ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ f.map f.point)
  change L (u • p + v • q) = _
  have h₁ : L p = (A.chart i).value t f := hp i hi k f he
  have h₂ : L q = (A.chart i).value t f := hq i hi k f he
  rw [map_add,map_smul,map_smul,h₁,h₂,← add_smul,huv,one_smul]

structure Regular (t : RealSpace a) (S : Set (RealSpace m)) : Prop where
  cover : ∀ x ∈ S, ∃ i, x ∈ (A.chart i).patch t
  extension : ∀ i x, x ∈ S → x ∈ (A.chart i).patch t → Nonempty ((A.chart i).Extension t S x)
  overlap : ∀ k (f : Test S k) i j,
    f.atPoint ∈ (A.chart i).patch t → f.atPoint ∈ (A.chart j).patch t →
      (A.chart i).value t f = (A.chart j).value t f

variable {A}

theorem Regular.allowed (h : A.Regular t S) {i : Fin A.count} {x : RealSpace m}
    (e : (A.chart i).Extension t S x) : e.ambient x ∈ A.allowed t S x := by
  intro j hj k f he
  subst x
  exact (e.value f rfl).trans (h.overlap k f i j (e.contains f.mem) hj)

theorem Regular.local_choice (h : A.Regular t S) (x : RealSpace m) (hx : x ∈ S) :
    ∃ g : Field n m, ContDiffAt ℝ 1 g x ∧ ∀ᶠ y in 𝓝 x, g y ∈ A.allowed t S y := by
  obtain ⟨i,hi⟩ := h.cover _ hx
  obtain ⟨e⟩ := h.extension i x hx hi
  refine ⟨e.ambient,e.regular,?_⟩
  filter_upwards [e.holds] with y hy
  obtain ⟨r,hr⟩ := hy
  simpa only [Chart.Extension.ambient,hr] using h.allowed r

structure Realizes (A : Atlas a n m) (t : RealSpace a) (S : Set (RealSpace m)) (η : Field n m) : Prop where
  smooth : ∀ x ∈ S, ContDiffAt ℝ 1 η x
  allowed : ∀ x ∈ S, η x ∈ A.allowed t S x

theorem Realizes.value {η : Field n m} (h : A.Realizes t S η) (f : Test S k) {i : Fin A.count}
    (hi : f.atPoint ∈ (A.chart i).patch t) :
    pullback f.map η f.point = (A.chart i).value t f :=
  h.allowed _ f.mem i hi k f rfl

theorem Realizes.unique {η θ : Field n m} (h : A.Realizes t S η) (h' : A.Realizes t S θ)
    (hg : A.Regular t S) : Same S η θ := by
  intro k g x hx hy
  let f : Test S k := ⟨g,x,hx,hy⟩
  obtain ⟨i,hi⟩ := hg.cover _ f.mem
  exact (h.value f hi).trans (h'.value f hi).symm

end Atlas

end SharpPeriods.Intrinsic
