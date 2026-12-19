module

public import PeriodIntrinsic.Simplex
public import PeriodWitness.Theorem

@[expose] public section

/-!
# Representing a scalar function by one bounded semialgebraic integral
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set MeasureTheory Counts Triangulating Forms

open Volumes hiding Fits
open Cycles.Size (Fits height)

variable {a n m d N j : ℕ} {U W : Set (RealSpace a)} {f : RealSpace a → ℝ}

/-- The integral may make sense on slots outside U. No charge is made for U. -/
def Scalar (U : Set (RealSpace a)) (f : RealSpace a → ℝ) (d : ℕ) : Prop :=
  ∃ (n : ℕ) (S : RealSpace a → Set (RealSpace n)) (w : RealSpace a → RealSpace n → ℝ),
    a+(n+1) ≤ d ∧ Signs (familyGraph S w) d ∧ ∀ t ∈ U, t ∈ convergence S w ∧ Volumes.value S w t = f t

namespace Scalar

theorem mono (h : Scalar U f d) (hd : d ≤ N) : Scalar U f N := by
  obtain ⟨n,S,w,ha,hg,he⟩ := h
  exact ⟨n,S,w,ha.trans hd,hg.mono hd,he⟩

theorem on {g : RealSpace a → ℝ} (h : Scalar W f d) (hu : U ⊆ W) (he : EqOn f g U) : Scalar U g d := by
  obtain ⟨n,S,w,ha,hg,hv⟩ := h
  exact ⟨n,S,w,ha,hg,fun t ht => ⟨(hv t (hu ht)).1,((hv t (hu ht)).2).trans (he ht)⟩⟩

theorem graph (h : Scalar U f d) {P : ℕ → ℕ} (hP : IntegralBound P) :
    GraphOn U (fun t (_ : Fin 1) => f t) (simplexCost P d) (simplexCost P d) := by
  obtain ⟨n,S,w,ha,hs,hv⟩ := h
  have hd : d ≤ height d 34 := ascend 34 d
  obtain ⟨q,hq,hb⟩ := Tests.formula hs
  have hc := (hP (height d 34) _ _ _ _ (ha.trans hd) hd le_rfl q _ _ hb hq).1
  let j := Fin.castAdd a (0 : Fin 1)
  have hh := graph_copy hc (Copy.right 1 a) j
  refine ⟨_,hh.enlarge (by unfold simplexCost; omega) (by unfold simplexCost; omega),fun t ht v => ?_⟩
  simp only [mem_ofPred_eq,back_app,j,Fin.append_left,(hv t ht).2]
  exact ⟨fun hv => funext fun i => (congrArg v (Fin.eq_zero i)).trans hv.2,
    fun he => ⟨(hv t ht).1,congrFun he 0⟩⟩

end Scalar

theorem Atlas.Bounded.simplex {A : Atlas a n m} (h : A.Bounded N j) (L : ℂ →L[ℝ] ℝ)
    {g : RealSpace (a+n) → RealSpace m} (hg : Low N j (· ∈ mapGraph (box W (Cycles.simplex n)) g))
    (ha : Fits N j a) (hn : Fits N j n) (hm : Fits N j m) (hu : U ⊆ W)
    (he : ∀ t ∈ U, ∃ (S : Set (RealSpace m)) (ω : Field n m),
      A.Regular t S ∧ A.Realizes t S ω ∧ MapsTo (Jet.slice g t) (Cycles.simplex n) S ∧
      ContinuousOn (Jet.slice g t) (Cycles.simplex n) ∧ L (simplexIntegral (Jet.slice g t) ω) = f t) :
    Scalar U f (upper (j+42) N) := by
  refine ⟨n,_,_,(ha.add (hn.add (Size.Fits.one N))).widen (by omega),h.density hg ha hn hm L,?_⟩
  intro t ht
  obtain ⟨S,ω,hr,hω,hg',hc,hf⟩ := he t ht
  have h' := hω.integral hr (hu ht) hg' (Tests.specialize hg (hu ht)) hc L
  exact ⟨h'.1,h'.2.trans hf⟩

end SharpPeriods.Intrinsic
