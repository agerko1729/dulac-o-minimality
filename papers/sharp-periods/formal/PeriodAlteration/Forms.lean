module

public import PeriodAlteration.Probes

@[expose] public section

/-!
# Implicit analytic splitting into coprime factors
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Coefficient coordinates for monic polynomials
-/

section Forms

namespace Clusters

open Polynomial

variable {r s : ℕ}

def lower (c : Space r) : Polynomial ℂ := ∑ i, C (c i) * X^i.val

def form (c : Space r) := X^r + lower c

def coeffs (r : ℕ) (p : Polynomial ℂ) : Space r := fun i => p.coeff i.val

theorem lower_coeff (c : Space r) (k : ℕ) :
    (lower c).coeff k = if h : k < r then c ⟨k,h⟩ else 0 := by
  unfold lower
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : k < r
  · have he (i : Fin r) : (k = i.val) = (⟨k,h⟩ = i) :=
      propext ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    simp [h,he]
  rw [dite_eq_right h]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

theorem lower_degree (c : Space r) : (lower c).degree < ↑r :=
  (degree_lt_iff_coeff_zero ..).mpr fun i hi => by simp [lower_coeff,Nat.not_lt.mpr hi]

theorem form_monic (c : Space r) : (form c).Monic := monic_X_pow_add (lower_degree c)

@[simp] theorem form_deg (c : Space r) : (form c).degree = ↑r := by
  unfold form
  rw [degree_add_eq_left_of_degree_lt (by simpa using lower_degree c),degree_X_pow]

@[simp] theorem form_nat (c : Space r) : (form c).natDegree = r :=
  natDegree_eq_of_degree_eq_some (form_deg c)

theorem form_coeff (c : Space r) (k : ℕ) :
    (form c).coeff k = if h : k < r then c ⟨k,h⟩ else if k = r then 1 else 0 := by
  simp only [form,coeff_add,coeff_X_pow,lower_coeff]
  split <;> split <;> simp_all
  omega

@[simp] theorem coeffs_form (c : Space r) : coeffs r (form c) = c :=
  funext fun i => by simp [coeffs,form_coeff]

theorem form_coeffs {p : Polynomial ℂ} (h : p.Monic) (hn : p.natDegree = r) :
    form (coeffs r p) = p := by
  ext i
  rw [form_coeff]
  split
  · rfl
  split
  · subst i
    simpa [hn] using h.coeff_natDegree.symm
  symm
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem form_eval (c : Space r) (t : ℂ) :
    (form c).eval t = t^r + ∑ i, c i * t^i.val := by
  simp [form,lower,eval_finsetSum]

def splitProduct (r s : ℕ) (p : Space (r+s)) : Space (r+s) :=
  let w := splitSpace r s p
  coeffs (r+s) (form w.1 * form w.2)

theorem split_form (p : Space (r+s)) :
    form (splitProduct r s p) = form (splitSpace r s p).1 * form (splitSpace r s p).2 :=
  form_coeffs ((form_monic _).mul (form_monic _))
    (by simp [(form_monic _).natDegree_mul (form_monic _)])

theorem form_poly (k : ℕ) : PolyMap (fun c : Space r => (form c).coeff k) := by
  simp only [form_coeff]
  by_cases h : k < r
  · simp only [dite_eq_left h]
    exact axis_poly _
  simp only [dite_eq_right h]
  exact .const _

theorem split_poly (r s : ℕ) : PolyMap (splitProduct r s) := by
  let h := PolyMap.linear (splitSpace r s).toContinuousLinearMap
  apply PolyMap.pi
  intro i
  unfold splitProduct coeffs
  simp only [coeff_mul]
  exact PolyMap.sum _ fun j _ =>
    ((form_poly j.1).comp (PolyMap.fst.comp h)).mul ((form_poly j.2).comp (PolyMap.snd.comp h))
end Clusters

end Forms

/-!
## The Jacobian of multiplication of coprime monic factors
-/

section Jacobian

namespace Clusters

open Polynomial

variable {r s : ℕ}

def valueL (r : ℕ) (z : ℂ) : Space r →L[ℂ] ℂ :=
  ∑ i : Fin r, z^i.val • ContinuousLinearMap.proj i

theorem valueL_eq (z : ℂ) (c : Space r) : valueL r z c = (lower c).eval z := by
  simp [valueL,lower,eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem form_der (c : Space r) (z : ℂ) :
    HasFDerivAt (fun t => (form t).eval z) (valueL r z) c := by
  have he : (fun t : Space r => (form t).eval z) = fun t => z^r + valueL r z t := by
    ext t; simp [form,valueL_eq]
  rw [he]
  exact (valueL r z).hasFDerivAt.const_add _

theorem split_der (c v : Space (r+s)) :
    lower (D (splitProduct r s) c v) =
      form (splitSpace r s c).1 * lower (splitSpace r s v).2 +
      form (splitSpace r s c).2 * lower (splitSpace r s v).1 := by
  let L := (splitSpace r s).toContinuousLinearMap
  let L₁ := (ContinuousLinearMap.fst ℂ (Space r) (Space s)).comp L
  let L₂ := (ContinuousLinearMap.snd ℂ (Space r) (Space s)).comp L
  apply Polynomial.funext
  intro z
  have h := (form_der _ z).comp c ((split_poly r s).analytic c).differentiableAt.hasFDerivAt
  have h' := ((form_der _ z).comp c L₁.hasFDerivAt).mul ((form_der _ z).comp c L₂.hasFDerivAt)
  have he : (fun t => (form t).eval z) ∘ splitProduct r s =
      ((fun t => (form t).eval z) ∘ L₁) * ((fun t => (form t).eval z) ∘ L₂) := by
    funext t
    simp only [Function.comp_apply,Pi.mul_apply,split_form,eval_mul]
    rfl
  rw [he] at h
  have hd := congrArg (fun l : Space (r+s) →L[ℂ] ℂ => l v) (h.unique h')
  change valueL _ z (D (splitProduct r s) c v) =
    (form (L₁ c)).eval z * valueL _ z (L₂ v) + (form (L₂ c)).eval z * valueL _ z (L₁ v) at hd
  simp only [valueL_eq] at hd
  rw [eval_add,eval_mul,eval_mul]
  exact hd

@[simp] theorem lower_zero : lower (0 : Space r) = 0 := by simp [lower]

theorem eq_zero_of_lower_eq_zero {v : Space r} (h : lower v = 0) : v = 0 := by
  ext i
  simpa [lower_coeff] using congrArg (fun p : Polynomial ℂ => p.coeff i.val) h

theorem split_inj {c v : Space (r+s)}
    (hc : IsCoprime (form (splitSpace r s c).1) (form (splitSpace r s c).2))
    (h : D (splitProduct r s) c v = 0) : v = 0 := by
  let p := (splitSpace r s c).1
  let q := (splitSpace r s c).2
  let a := (splitSpace r s v).1
  let b := (splitSpace r s v).2
  have he : form p * lower b + form q * lower a = 0 := by
    rw [← split_der,h,lower_zero]
  have ha : lower a = 0 := by
    have hd : form p ∣ form q * lower a := by
      rw [eq_neg_of_add_eq_zero_right he]
      exact dvd_neg.mpr (dvd_mul_right ..)
    exact eq_zero_of_dvd_of_degree_lt (hc.dvd_of_dvd_mul_left hd) (by simpa using lower_degree a)
  have hb : lower b = 0 := by
    rw [ha,mul_zero,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (form_monic p).ne_zero
  apply (splitSpace r s).injective
  rw [map_zero]
  exact Prod.ext (eq_zero_of_lower_eq_zero ha) (eq_zero_of_lower_eq_zero hb)

end Clusters

end Jacobian

/-!
## Implicit analytic splitting into coprime factors
-/

section FactorIFT

namespace Clusters

open Polynomial

variable {m r s : ℕ}

theorem split_local {c : Space (r+s)}
    (hc : IsCoprime (form (splitSpace r s c).1) (form (splitSpace r s c).2)) :
    ∃ v : Space (r+s) → Space (r+s), Regular v (splitProduct r s c) ∧
      v (splitProduct r s c) = c ∧ ∀ᶠ p in 𝓝 (splitProduct r s c), splitProduct r s (v p) = p := by
  let E := Space (r+s)
  let G (w : E × E) := splitProduct r s w.2 - w.1
  let p := (splitProduct r s c,c)
  have hg : PolyMap G := ((split_poly r s).comp .snd).sub .fst
  have hn : Nonsingular G p := by
    intro v hv
    apply split_inj hc
    have hh := (((split_poly r s).analytic c).differentiableAt.hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℂ E E).hasFDerivAt).sub (ContinuousLinearMap.fst ℂ E E).hasFDerivAt
    have ht := congrArg (fun l : (E × E) →L[ℂ] E => l (0,v)) hh.fderiv
    change D G p (0,v) = D (splitProduct r s) c v - 0 at ht
    rw [hv,sub_zero] at ht
    exact ht.symm
  obtain ⟨v,hv,he,hh⟩ := (hg.regular p).solve (sub_self _) hn
  exact ⟨v,hv,he,hh.mono fun _ h => sub_eq_zero.mp h⟩

theorem split_family {q : Space m → Space (r+s)} {x : Space m}
    (hq : Regular q x) {c : Space r} {b : Space s} (he : form (q x) = form c * form b)
    (hc : IsCoprime (form c) (form b)) :
    ∃ (f : Space m → Space r) (g : Space m → Space s), Regular f x ∧ Regular g x ∧
      f x = c ∧ g x = b ∧ ∀ᶠ t in 𝓝 x, form (q t) = form (f t) * form (g t) := by
  let l := splitSpace r s
  let u := l.symm (c,b)
  have hu : splitSpace r s u = (c,b) := l.apply_symm_apply _
  obtain ⟨v,hv,he',hh⟩ := split_local (c := u) (by simpa [hu] using hc)
  have hval : splitProduct r s u = q x := by simp [splitProduct,hu,← he]
  rw [hval] at hv he' hh
  let w t := l (v (q t))
  have hw : Regular w x := (hv.comp hq).post (.linear l.toContinuousLinearMap)
  have h₀ : w x = (c,b) := by unfold w; rw [he']; exact hu
  refine ⟨fun t => (w t).1,fun t => (w t).2,hw.post .fst,hw.post .snd,congrArg Prod.fst h₀,
    congrArg Prod.snd h₀,?_⟩
  filter_upwards [hq.analytic.continuousAt.eventually hh] with t ht
  exact (congrArg form ht.symm).trans (split_form _)
end Clusters

end FactorIFT

end
end SharpPeriods.Alteration
