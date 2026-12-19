module

public import PeriodIntrinsic.Quotients
public import Mathlib.Analysis.Analytic.Polynomial

@[expose] public section

/-!
# Local extensions of rational chart maps and their compositions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Filter Volumes Forms

open scoped Topology

variable {a m n k l : ℕ}

/-- Local ambient lifts agreeing with the given function on its source. -/
def RegularOn (Q : Set (RealSpace k)) (g : RealSpace k → RealSpace l) :=
  ∀ x ∈ Q, ∃ h, ContDiffAt ℝ 2 h x ∧ ∀ᶠ y in 𝓝 x, y ∈ Q → h y = g y

namespace RegularOn

variable {Q : Set (RealSpace k)} {S : Set (RealSpace l)}
  {g : RealSpace k → RealSpace l} {f : RealSpace l → RealSpace m}

theorem of_diff (h : ∀ x ∈ Q, ContDiffAt ℝ 2 g x) : RegularOn Q g :=
  fun x hx => ⟨g,h x hx,Eventually.of_forall (fun _ _ => rfl)⟩

theorem ratios (p q : Fin l → RPoly k)
    (he : ∀ x ∈ Q, ∀ i, MvPolynomial.eval x (q i) ≠ 0 ∧
      g x i = MvPolynomial.eval x (p i) / MvPolynomial.eval x (q i)) : RegularOn Q g := by
  intro x hx
  let h : RealSpace k → RealSpace l := fun y i => MvPolynomial.eval y (p i) / MvPolynomial.eval y (q i)
  refine ⟨h,contDiffAt_pi.mpr fun i => ?_,Eventually.of_forall fun y hy => funext fun i => (he y hy i).2.symm⟩
  have hw (r : RPoly k) : ContDiffAt ℝ 2 (fun y => MvPolynomial.eval y r) x :=
    (AnalyticOnNhd.eval_mvPolynomial r x (mem_univ _)).contDiffAt
  exact (hw (p i)).div (hw (q i)) (he x hx i).1

theorem comp (hf : RegularOn S f) (hg : RegularOn Q g) (hm : MapsTo g Q S) : RegularOn Q (f ∘ g) := by
  intro x hx
  obtain ⟨u,hu,he⟩ := hg x hx
  have hu' : u x = g x := he.self_of_nhds hx
  obtain ⟨v,hv,he'⟩ := hf (u x) (hu'.symm ▸ hm hx)
  refine ⟨v ∘ u,hv.comp _ hu,?_⟩
  filter_upwards [he,hu.continuousAt.eventually he'] with y hy hy'
  intro h
  exact (hy' ((hy h).symm ▸ hm h)).trans (congrArg f (hy h))

theorem append {h : RealSpace k → RealSpace m} (hg : RegularOn Q g) (hh : RegularOn Q h) :
    RegularOn Q (fun z => Fin.append (g z) (h z)) := by
  intro x hx
  obtain ⟨u,hu,he⟩ := hg x hx
  obtain ⟨v,hv,he'⟩ := hh x hx
  refine ⟨fun z => Fin.append (u z) (v z),?_,?_⟩
  · apply contDiffAt_pi.mpr
    refine Fin.addCases ?_ ?_
    · intro i
      simpa only [Fin.append_left] using contDiffAt_pi.mp hu i
    · intro i
      simpa only [Fin.append_right] using contDiffAt_pi.mp hv i
  · filter_upwards [he,he'] with y hy hy'
    intro h₀
    rw [hy h₀,hy' h₀]

end RegularOn

theorem ListChart.regular (A : ListChart a n m) (hc : RegularOn A.source A.coord)
    (hw : RegularOn (mapGraph A.source A.coord) A.coeff) : RegularOn A.source A.full :=
  hc.append (hw.comp ((RegularOn.of_diff (fun _ _ => contDiffAt_id)).append hc)
    (fun _ hx => mem_mapGraph.mpr ⟨hx,rfl⟩))

end SharpPeriods.Intrinsic
