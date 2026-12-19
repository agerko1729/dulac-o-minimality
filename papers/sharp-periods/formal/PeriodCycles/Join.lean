module

public import PeriodCycles.Boundary
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

@[expose] public section

/-!
# A simplex as the cone on its opposite face

The product of the interval and the opposite face maps
onto the simplex by the barycentric formula. Compactness
gives the quotient topology, also at the collapsed end.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport Convexity unitInterval

namespace Chains

variable {n : ℕ}

def baryPoint (w : Fin (n+1) → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : Delta n where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg i := by simpa using hw i
  total := by simpa [Finsupp.sum_fintype] using hs

@[simp] theorem bary_weights (w : Fin (n+1) → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (i : Fin (n+1)) : (baryPoint w hw hs).weights i = w i := by simp [baryPoint]

theorem continuous_weights (i : Fin (n+1)) : Continuous (fun x : Delta n => x.weights i) :=
  (continuous_apply _).comp (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous

def join (t : I) (x : Delta n) : Delta (n+1) := by
  let w : Fin (n+2) → ℝ := Fin.cons (1-t.val) (fun j => t.val * x.weights j)
  have hw : ∀ i, 0 ≤ w i := by
    refine Fin.cases ?_ (fun j => ?_)
    · exact sub_nonneg.mpr t.2.2
    · simpa only [w,Fin.cons_succ] using mul_nonneg t.2.1 (x.weights_nonneg j)
  exact baryPoint w hw (by simp [w,Fin.sum_univ_succ,← Finset.mul_sum])

@[simp] theorem join_zero (t : I) (x : Delta n) : (join t x).weights 0 = 1-t.val := by
  simp [join]

@[simp] theorem join_succ (t : I) (x : Delta n) (i : Fin (n+1)) :
    (join t x).weights i.succ = t.val * x.weights i := by simp [join]

theorem continuous_join (n : ℕ) : Continuous (fun z : I × Delta n => join z.1 z.2) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Continuous (fun z : I × Delta n => (join z.1 z.2).weights 0)
    simp only [join_zero]
    fun_prop
  · change Continuous (fun z : I × Delta n => (join z.1 z.2).weights j.succ)
    simp only [join_succ]
    exact (continuous_subtype_val.comp continuous_fst).mul ((continuous_weights j).comp continuous_snd)

theorem join_surj (z : Delta (n+1)) : ∃ (t : I) (x : Delta n), join t x = z := by
  let s := ∑ i : Fin (n+1), z.weights i.succ
  have ht : z.weights 0 + s = 1 := (Fin.sum_univ_succ _).symm.trans z.total_of_fintype
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => z.weights_nonneg _
  let t : I := ⟨s,hs,by linarith [z.weights_nonneg 0]⟩
  have h : ∃ x : Delta n, ∀ i, s*x.weights i = z.weights i.succ := by
    by_cases h0 : s=0
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => z.weights_nonneg i.succ)).mp h0
      exact ⟨.single 0,fun i => by rw [h0,zero_mul,hz _ (Finset.mem_univ _)]⟩
    let w (i : Fin (n+1)) := z.weights i.succ / s
    have hw : ∑ i, w i = 1 := by
      unfold w
      simp only [div_eq_mul_inv,← Finset.sum_mul]
      exact mul_inv_cancel₀ h0
    refine ⟨baryPoint w (fun i => div_nonneg (z.weights_nonneg _) hs) hw,fun i => ?_⟩
    rw [bary_weights]
    exact mul_div_cancel₀ _ h0
  obtain ⟨x,hx⟩ := h
  refine ⟨t,x,?_⟩
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [join_zero]
    exact sub_eq_iff_eq_add.mpr ht.symm
  · rw [join_succ]
    exact hx _

theorem join_quotient (n : ℕ) : Topology.IsQuotientMap (fun z : I × Delta n => join z.1 z.2) := by
  have : T2Space (Delta (n+1)) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  exact Topology.IsQuotientMap.of_surjective_continuous (fun x => by
    obtain ⟨t,y,he⟩ := join_surj x
    exact ⟨(t,y),he⟩) (continuous_join n)

theorem join_inj {s t : I} {x y : Delta n} (h : join s x = join t y) :
    s = t ∧ (s = 0 ∨ x = y) := by
  have he := congrArg (fun z => z.weights 0) h
  simp only [join_zero] at he
  have hh : s = t := Subtype.ext (sub_right_inj.mp he)
  subst t
  refine ⟨rfl,?_⟩
  by_cases hs : s=0
  · exact .inl hs
  right
  ext i
  have hn : (s:ℝ) ≠ 0 := fun he' => hs (Subtype.ext he')
  apply mul_left_cancel₀ hn
  simpa only [join_succ] using congrArg (fun z => z.weights i.succ) h

end Chains

end SharpPeriods.Cycles
