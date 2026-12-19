module

public import PeriodIntrinsic.Selection
public import PeriodIntrinsic.Exterior

@[expose] public section

/-!
# A global representative in ambient space from local formulas
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Filter Stokes Forms

variable {a k m n : ℕ} {t : RealSpace a} {S Z : Set (RealSpace m)}
  {A : Atlas a n m} {B : Atlas a n.pred m}

namespace Atlas

theorem Regular.exists_form (h : A.Regular t S) : ∃ ω, A.Realizes t S ω := by
  obtain ⟨ω,hω⟩ := smooth_choice A.convex h.local_choice
  exact ⟨ω,fun x hx => (hω x hx).1,fun x hx => (hω x hx).2⟩

def sectionAt (A : Atlas a n m) (t : RealSpace a) (S : Set (RealSpace m)) : Field n m := by
  classical
  exact if h : A.Regular t S then h.exists_form.choose else 0

theorem Regular.realizes (h : A.Regular t S) : A.Realizes t S (A.sectionAt t S) := by
  rw [sectionAt,dite_eq_left h]
  exact h.exists_form.choose_spec

structure Relative (A : Atlas a n m) (B : Atlas a n.pred m)
    (t : RealSpace a) (S Z : Set (RealSpace m)) : Prop where
  top : A.Regular t S
  lower : n ≠ 0 → B.Regular t Z
  closed : A.Closed t S
  zero : n = 0 → ∀ k (f : Test Z k) i, f.atPoint ∈ (A.chart i).patch t → (A.chart i).value t f = 0
  equation : n ≠ 0 → ∀ k (f : Test Z k) i j,
    f.atPoint ∈ (A.chart i).patch t → f.atPoint ∈ (B.chart j).patch t →
    (A.chart i).value t f = boundary n B j t f

theorem Relative.identity (h : Relative A B t S Z) (hz : Z ⊆ S) :
    Same Z (A.sectionAt t S) (Stokes.primitive n (B.sectionAt t Z)) := by
  intro k g x hx hy
  let f : Test Z k := ⟨g,x,hx,hy⟩
  obtain ⟨i,hi⟩ := h.top.cover _ (hz f.mem)
  refine (h.top.realizes.value (f.widen hz) hi).trans ?_
  by_cases hn : n = 0
  · subst n
    exact (h.zero rfl _ f _ hi).trans (by ext; rfl)
  · obtain ⟨j,hj⟩ := (h.lower hn).cover _ f.mem
    exact (h.equation hn _ f _ _ hi hj).trans ((h.lower hn).realizes.boundary (h.lower hn) f hj).symm

theorem Relative.pair {X : Type} [TopologicalSpace X] {f : C(X,RealSpace m)} {T : Set X}
    (h : Relative A B t (range f) (f '' T)) :
    ClosedPair T f (A.sectionAt t (range f)) (B.sectionAt t (f '' T)) :=
  ⟨fun _ => h.top.realizes.smooth _ (mem_range_self _),
    fun hn _ hx => (h.lower hn).realizes.smooth _ (mem_image_of_mem _ hx),
    (h.top.realizes.closed h.top h.closed).agrees,(h.identity (image_subset_range _ _)).agrees⟩

end Atlas

end SharpPeriods.Intrinsic
