module

public import PeriodAlteration.Forms

@[expose] public section

/-!
# Finding two coprime factors of smaller degree
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Factoring a monic complex polynomial with labels for multiplicities
-/

section Tuples

namespace Clusters

open Polynomial Probe

variable {r s : ℕ}

theorem factors_monic (z : Space r) : (factors z).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

@[simp] theorem factors_degree (z : Space r) : (factors z).natDegree = r := by
  simp [factors]

theorem factors_cons (b : ℂ) (z : Space r) :
    factors (Fin.cons b z) = (X-C b) * factors z := by
  unfold factors; rw [Fin.prod_univ_succ]; simp

theorem factors_append (y : Space r) (z : Space s) :
    factors (Fin.append y z) = factors y * factors z := by
  unfold factors; rw [Fin.prod_univ_add]; simp

theorem factors_zero (r : ℕ) : factors (0 : Space r) = X^r := by simp [factors]

theorem factors_root (z : Space r) (i : Fin r) : (factors z).IsRoot (z i) :=
  dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

theorem tuple {q : Polynomial ℂ} (h : q.Monic) (hn : q.natDegree = r) :
    ∃ z : Space r, q = factors z := by
  induction r generalizing q with
  | zero =>
    refine ⟨0,?_⟩
    rw [← form_coeffs h hn]
    simp [form,lower,factors]
  | succ r ih =>
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root q (by
      rw [degree_eq_natDegree h.ne_zero,hn]; exact_mod_cast Nat.succ_ne_zero r)
    obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr ha
    have hm := (monic_X_sub_C a).of_mul_monic_left (hp ▸ h)
    have he : p.natDegree = r := by
      rw [hp,(monic_X_sub_C a).natDegree_mul hm,natDegree_X_sub_C] at hn
      omega
    obtain ⟨z,hz⟩ := ih hm he
    exact ⟨Fin.cons a z,by rw [hp,hz,factors_cons]⟩

theorem factors_next (z : Space r) : (factors z).nextCoeff = -(∑ i, z i) := by
  rw [factors,Monic.nextCoeff_prod _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [nextCoeff_X_sub_C,Finset.sum_neg_distrib]

theorem factors_shift (z : Space r) (b : ℂ) :
    (factors z).comp (X+C b) = factors (fun i => z i - b) := by
  unfold factors
  rw [prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  rw [sub_comp,X_comp,C_comp,map_sub]
  ring

theorem scale_linear (b c : ℂ) : (X-C b).scaleRoots c = X - C (c*b) := by
  ext i
  simp only [coeff_scaleRoots,natDegree_X_sub_C,coeff_sub,coeff_X,coeff_C]
  rcases i with _ | _ | i <;> simp [mul_comm]

theorem factors_scale (z : Space r) (b : ℂ) :
    (factors z).scaleRoots b = factors (fun i => b*z i) := by
  have he (S : Finset (Fin r)) :
      (∏ i ∈ S, (X-C (z i))).scaleRoots b = ∏ i ∈ S, (X-C (b*z i)) := by
    induction S using Finset.induction_on with
    | empty => ext j; simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,mul_scaleRoots_of_noZeroDivisors,scale_linear,ih]
  exact he _

theorem centered_affine (z : Space r) (hr : 0 < r) (a b : ℂ) :
    centered (fun i => a+b*z i) = (centered z).scaleRoots b := by
  have he : mean (fun i => a+b*z i) = a + b * mean z := by
    have hn : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    simp only [mean,Finset.sum_add_distrib,Finset.sum_const,Finset.card_fin,nsmul_eq_mul,← Finset.mul_sum,
      mul_add,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
    ring
  rw [centered,centered,factors_scale,he]
  congr 1
  ext i
  ring

end Clusters

end Tuples

/-!
## Polynomial recentering and the mean of the roots
-/

section Midpoint

namespace Clusters

open Polynomial Probe

variable {r : ℕ}

def mid (c : Space r) := -(r:ℂ)⁻¹ * (form c).coeff (r-1)

def move (c : Space r) : Space r := coeffs r ((form c).comp (X+C (mid c)))

theorem mid_poly : PolyMap (mid (r := r)) :=
  (PolyMap.const _).mul (form_poly _)

theorem mid_mean (hr : 0 < r) {c z : Space r} (he : form c = factors z) : mid c = mean z := by
  have h := nextCoeff_of_natDegree_pos (p := factors z) (by simpa using hr)
  rw [factors_degree,factors_next] at h
  simp only [mid,he,← h,neg_mul_neg,mean]

theorem move_factors (hr : 0 < r) {c z : Space r} (he : form c = factors z) :
    form (move c) = centered z := by
  unfold move
  rw [mid_mean hr he,he,factors_shift]
  exact form_coeffs (factors_monic _) (factors_degree _)

theorem move_form (c : Space r) :
    form (move c) = (form c).comp (X+C (mid c)) := by
  obtain ⟨z,he⟩ := tuple (form_monic c) (form_nat c)
  unfold move
  rw [he,factors_shift]
  exact form_coeffs (factors_monic _) (factors_degree _)

theorem move_back {c z : Space r} (he : form (move c) = factors z) :
    form c = factors (fun i => mid c + z i) := by
  rw [move_form] at he
  have hh := congrArg (fun p : Polynomial ℂ => p.comp (X+C (-mid c))) he
  rw [comp_assoc,add_comp,X_comp,C_comp,map_neg,neg_add_cancel_right,comp_X] at hh
  rw [← map_neg,factors_shift] at hh
  simpa [add_comm] using hh

theorem move_next (hr : 0 < r) (c : Space r) : (form (move c)).coeff (r-1) = 0 := by
  obtain ⟨z,he⟩ := tuple (form_monic c) (form_nat c)
  have h := nextCoeff_of_natDegree_pos (p := form (move c)) (by simpa using hr)
  rw [form_nat] at h
  rw [← h,move_factors hr he,centered,factors_next]
  have hn : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp [mean,Finset.sum_sub_distrib,hn]

private theorem shifted_power (j k : ℕ) :
    PolyMap (fun c : Space r => ((X+C (mid c))^j).coeff k) := by
  induction j generalizing k with
  | zero => simp only [pow_zero]; exact .const _
  | succ j ih =>
    have hh (l : ℕ) : PolyMap (fun c : Space r => (X+C (mid c)).coeff l) := by
      simp only [coeff_add,coeff_C]
      by_cases h : l = 0
      · simp only [h,↓reduceIte]
        exact (PolyMap.const _).add mid_poly
      simp only [h,↓reduceIte]; exact .const _
    simp only [pow_succ,coeff_mul]
    exact PolyMap.sum _ fun i _ => (ih i.1).mul (hh i.2)

theorem move_poly : PolyMap (move (r := r)) := by
  apply PolyMap.pi
  intro i
  unfold move coeffs form lower
  simp only [add_comp,pow_comp,X_comp,sum_comp,mul_comp,C_comp,coeff_add,finsetSum_coeff,coeff_C_mul]
  exact (shifted_power _ _).add (PolyMap.sum _ fun j _ => (axis_poly j).mul (shifted_power _ _))

end Clusters

end Midpoint

/-!
## Finding two coprime factors of smaller degree
-/

section SplitCriterion

namespace Clusters

open Polynomial Probe

variable {r : ℕ}

theorem move_constant (hr : 0 < r) {c : Space r} {b : ℂ}
    (h : form c = (X-C b)^r) : move c = 0 := by
  have he : form c = factors (fun _ : Fin r => b) := by simpa [factors] using h
  have hm : mean (fun _ : Fin r => b) = b := by
    simp [mean,Nat.cast_ne_zero.mpr hr.ne']
  have hh : form (move c) = X^r := by
    rw [move_factors hr he,centered,hm]
    simp only [sub_self]
    exact factors_zero r
  have h₀ : form (0 : Space r) = X^r := by simp [form]
  simpa using congrArg (coeffs r) (hh.trans h₀.symm)

theorem split_exists {c : Space r} (hr : 0 < r) (h : move c ≠ 0) :
    ∃ (s t : ℕ), r = s+t ∧ s < r ∧ t < r ∧
      ∃ (p : Space s) (q : Space t), form c = form p * form q ∧ IsCoprime (form p) (form q) := by
  let P := form c
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root P (by rw [show P.degree = ↑r from form_deg c]; exact_mod_cast hr.ne')
  let s := rootMultiplicity a P
  have hp := form_monic c
  have hs : 0 < s := (rootMultiplicity_pos hp.ne_zero).mpr ha
  obtain ⟨q,hq,hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hp.ne_zero a
  let p := (X-C a)^s
  have he : form c = p*q := hq
  have hm := (monic_X_sub_C a).pow s
  have hn := hm.of_mul_monic_left (he ▸ hp)
  have hd : p.natDegree = s := by simp [p]
  have hy : r = s+q.natDegree := by
    rw [← hd,← (show p.Monic from hm).natDegree_mul hn,← he,form_nat]
  have ht : 0 < q.natDegree := by
    by_contra! hz
    have hv : q.natDegree = 0 := by omega
    have hx : q = 1 := by
      rw [← form_coeffs hn hv]
      simp [form,lower]
    have hsr : s = r := by omega
    exact h (move_constant hr (by simpa [hx,p,hsr] using he))
  refine ⟨s,q.natDegree,hy,by omega,by omega,coeffs s p,coeffs q.natDegree q,?_⟩
  rw [form_coeffs (p := p) hm hd,form_coeffs hn rfl]
  exact ⟨he,((irreducible_X_sub_C a).coprime_iff_not_dvd.mpr hq').pow_left⟩

theorem move_fixed {c : Space r} (h : (form c).coeff (r-1) = 0) : move c = c := by
  simp [move,mid,h]

end Clusters

end SplitCriterion

end
end SharpPeriods.Alteration
