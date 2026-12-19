module

public import PeriodAlteration.Compact

@[expose] public section

/-!
# Clearing the denominator of a polynomial after changing charts
-/

namespace SharpPeriods.Alteration

open Set Filter MvPolynomial
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Moving a point into the closed unit polydisc
-/

section Projective

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n m : ℕ}

theorem PolyMap.pow {f : E → ℂ} (hf : PolyMap f) (k : ℕ) : PolyMap (fun t => f t^k) := by
  induction k with
  | zero => simpa using (PolyMap.const (E := E) (1 : ℂ))
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem PolyMap.pi {f : E → Space n} (h : ∀ i, PolyMap (fun t => f t i)) : PolyMap f := by
  have he : f = fun t => ∑ i, f t i • Pi.single i 1 := by
    funext t
    simp only [← Pi.single_smul,smul_eq_mul,mul_one,Finset.univ_sum_single]
  rw [he]
  exact PolyMap.sum _ fun i _ => (h i).smul (.const _)

theorem PolyMap.evaluate (P : Fin n → Boxes.CPoly m) : PolyMap (AlgebraicChart.evaluate P) :=
  PolyMap.pi fun i => PolyMap.mv (P i)

namespace Projective

def den : Option (Fin n) → Space n → ℂ
  | none, _ => 1
  | some i, x => x i

def num (i : Option (Fin n)) (x : Space n) : Space n := fun j => if i = some j then 1 else x j

def change (i : Option (Fin n)) (x : Space n) := (den i x)⁻¹ • num i x

variable (i : Option (Fin n)) (x : Space n)

theorem den_poly : PolyMap (den i) := by
  cases i with
  | none => exact .const _
  | some i => exact .linear (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i)

theorem num_poly : PolyMap (num i) := by
  apply PolyMap.pi
  intro j
  by_cases h : i = some j
  · simp only [num,h,↓reduceIte]; exact .const _
  simp only [num,h,↓reduceIte]; exact .linear (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j)

theorem cont (h : den i x ≠ 0) : ContinuousAt (change i) x :=
  ((den_poly i).analytic x).continuousAt.inv₀ h |>.smul ((num_poly i).analytic x).continuousAt

@[simp] theorem den_change : den i (change i x) = (den i x)⁻¹ := by
  cases i <;> simp [change,num,den]

theorem change_change (h : den i x ≠ 0) : change i (change i x) = x := by
  unfold change at ⊢
  rw [show den i ((den i x)⁻¹ • num i x) = _ from den_change i x,inv_inv]
  ext j
  by_cases he : i = some j
  · subst i; simp [den,num]
  · simp [num,he,h]

theorem full (h : den i x ≠ 0) : Full (change i) x := by
  have h' : den i (change i x) ≠ 0 := by simp [h]
  refine Full.of_inverse (a := change i) ?_ ?_
  · simpa [change_change i x h] using (cont i _ h').tendsto
  exact (((den_poly i).analytic _).continuousAt.eventually_ne h').mono fun y hy => change_change i y hy

theorem choose_chart (t : Space n) :
    ∃ i, 1 ≤ ‖den i t‖ ∧ ‖change i t‖ ≤ 1 := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i : Option (Fin n) => ‖den i t‖) Finset.univ_nonempty
  have h : 1 ≤ ‖den j t‖ := by simpa [den] using hj none (Finset.mem_univ _)
  refine ⟨j,h,(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_⟩
  have he : ‖num j t k‖ ≤ ‖den j t‖ := by
    unfold num
    split
    · simpa using h
    · exact hj (some k) (Finset.mem_univ _)
  simp only [change,Pi.smul_apply,norm_smul,norm_inv]
  exact (inv_mul_le_one₀ (lt_of_lt_of_le zero_lt_one h)).mpr he

end Projective

end Projective

/-!
## Clearing the denominator of a polynomial after changing charts
-/

section Pullback

namespace Projective

open MvPolynomial

variable {n : ℕ} (i : Option (Fin n))

private theorem clear_den (P : Boxes.CPoly n) :
    ∃ (k : ℕ) (g : Space n → ℂ), PolyMap g ∧
      ∀ t, den i t ≠ 0 → g t = den i t ^ k * eval (change i t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0,fun _ => a,.const _,fun _ _ => by simp⟩
  | add a b ha hb =>
    obtain ⟨k,g,hg,heg⟩ := ha
    obtain ⟨l,f,hf,hef⟩ := hb
    refine ⟨k+l,_,(hg.mul ((den_poly i).pow l)).add (hf.mul ((den_poly i).pow k)),?_⟩
    intro t ht
    simp only [heg t ht,hef t ht,map_add,pow_add]
    ring
  | mul_X a j ha =>
    obtain ⟨k,g,hg,heg⟩ := ha
    refine ⟨k+1,_,hg.mul ((num_poly i).post (ContinuousLinearMap.proj j)),?_⟩
    intro t ht
    change g t * num i t j = _
    rw [heg t ht,pow_succ,map_mul,eval_X]
    have hh : den i t * change i t j = num i t j := by simp [change,ht]
    rw [← hh]; ring

structure Pull (P : Boxes.CPoly n) where
  Q : Boxes.CPoly n
  k : ℕ
  nonzero : Q ≠ 0
  eqn : ∀ t, den i t ≠ 0 → pol Q t = den i t ^ k * pol P (change i t)

theorem pull {P : Boxes.CPoly n} (hp : P ≠ 0) : Nonempty (Pull i P) := by
  obtain ⟨k,g,hg,he⟩ := clear_den i P
  obtain ⟨Q,hQ⟩ := hg.polynomial
  have hh (t) (ht : den i t ≠ 0) : pol Q t = den i t ^ k * pol P (change i t) :=
    (hQ t).trans (he t ht)
  refine ⟨⟨Q,k,?_,hh⟩⟩
  intro h
  have hn : den i 1 ≠ 0 := by cases i <;> simp [den]
  apply nonzero_poly hp 1
  filter_upwards [((den_poly i).analytic _).continuousAt.eventually_ne hn] with t ht
  have ht' : den i (change i t) ≠ 0 := by simp [ht]
  have h₀ := hh (change i t) ht'
  rw [h,change_change i t ht] at h₀
  exact (mul_eq_zero.mp (h₀.symm.trans (map_zero _))).resolve_left (pow_ne_zero _ ht')

end Projective

end Pullback

end
end SharpPeriods.Alteration
