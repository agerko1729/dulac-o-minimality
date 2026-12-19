module

public import PeriodTriangulation.Shape

@[expose] public section

/-!
# Weighted averages on a face

For nonnegative weights, equality in an averaged
pointwise inequality is decided by the support
of the weights.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open Set Cycles.Transport.Flags Cycles.Chains
open scoped Classical

variable {V : Type} [Fintype V]

def average (x f : Vector V) := ∑ i, x i * f i

namespace average

variable {x f g : Vector V}

theorem continuous (f : Vector V) : Continuous (fun x => average x f) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)

theorem const (x : Vector V) (a : ℝ) : average x (fun _ => a) = (∑ i, x i)*a := by
  rw [average,Finset.sum_mul]

theorem unit (h : x ∈ std V) (a : ℝ) : average x (fun _ => a) = a := by rw [const,h.2,one_mul]

omit [Fintype V] in
theorem term_le (hx : 0 ≤ x) (h : ∀ i, x i ≠ 0 → f i ≤ g i) (i : V) : x i*f i ≤ x i*g i := by
  by_cases hi : x i = 0
  · simp only [hi,zero_mul,le_refl]
  · exact mul_le_mul_of_nonneg_left (h _ hi) (hx i)

theorem le (hx : 0 ≤ x) (h : ∀ i, x i ≠ 0 → f i ≤ g i) : average x f ≤ average x g :=
  Finset.sum_le_sum (fun i _ => term_le hx h i)

theorem eq (h : ∀ i, x i ≠ 0 → f i = g i) : average x f = average x g := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i = 0
  · simp [hi]
  · rw [h _ hi]

theorem eq_iff (hx : 0 ≤ x) (h : ∀ i, x i ≠ 0 → f i ≤ g i) :
    average x f = average x g ↔ ∀ i, x i ≠ 0 → f i = g i := by
  refine ⟨fun he i hi => ?_,eq⟩
  apply mul_left_cancel₀ hi
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => term_le hx h j)).mp he i (Finset.mem_univ _)

end average

def rowSum {L : Type} [Fintype L] (x : Vector (V × L)) (v : V) := ∑ j, x (v,j)

namespace rowSum

variable {L : Type} [Fintype L] {x y : Vector (V × L)}

omit [Fintype V] in
theorem continuous : Continuous (rowSum : Vector (V × L) → Vector V) :=
  continuous_pi fun v => continuous_finsetSum _ (fun j _ => continuous_apply (v,j))

omit [Fintype V] in
theorem nonneg (hx : 0 ≤ x) : 0 ≤ rowSum x :=
  fun v => Finset.sum_nonneg (fun j _ => hx (v,j))

theorem std_mem (h : x ∈ std (V × L)) : rowSum x ∈ std V :=
  ⟨nonneg h.1,(Fintype.sum_prod_type x).symm.trans h.2⟩

theorem lift_mem (hx : 0 ≤ x) (h : rowSum x ∈ std V) : x ∈ std (V × L) :=
  ⟨hx,(Fintype.sum_prod_type x).trans h.2⟩

omit [Fintype V] in
theorem ne_iff (hx : 0 ≤ x) (v : V) : rowSum x v ≠ 0 ↔ ∃ i, x (v,i) ≠ 0 := by
  unfold rowSum
  simp only [ne_eq,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hx (v,i)),Finset.mem_univ,true_implies,not_forall]

theorem support_sub (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : support x ⊆ support y) :
    support (rowSum x) ⊆ support (rowSum y) := by
  intro v hv
  obtain ⟨j,hj⟩ := (ne_iff hx v).mp ((mem_support v).mp hv)
  exact (mem_support v).mpr ((ne_iff hy v).mpr ⟨j,support_transfer hs hj⟩)

theorem support_eq (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : support x = support y) :
    support (rowSum x) = support (rowSum y) :=
  Finset.Subset.antisymm (support_sub hx hy hs.subset) (support_sub hy hx hs.symm.subset)

theorem average_proj (x : Vector (V × L)) (f : Vector V) : average (rowSum x) f = average x (f ∘ Prod.fst) := by
  simp only [average,Fintype.sum_prod_type,Function.comp_apply,rowSum,Finset.sum_mul]

end rowSum


end SharpPeriods.Triangulating
