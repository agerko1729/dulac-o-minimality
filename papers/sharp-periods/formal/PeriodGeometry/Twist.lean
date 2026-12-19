module

public import PeriodGeometry.RingFrame

@[expose] public section

/-!
# Moving a local logarithmic lattice

A derivation preserving the maximal ideal of a discrete
valuation ring differentiates every nonzero rational
function logarithmically. A scalar twist therefore
preserves stability. Any full lattice can be enlarged
to contain the standard rows by one such twist.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix IsDiscreteValuationRing IsLocalRing

namespace SharpPeriods.Lattice

variable {R K ι : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {r : ℕ}

theorem integral_multiple (N : Submodule R (Row K r)) {x : Row K r}
    (hx : x ∈ Submodule.span K (N : Set (Row K r))) :
    ∃ c : R, c ≠ 0 ∧ c • x ∈ N := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1,one_ne_zero,by rwa [one_smul]⟩
  | zero => exact ⟨1,one_ne_zero,by simp⟩
  | add x y _ _ h h' =>
    obtain ⟨c,hc,hh⟩ := h
    obtain ⟨d,hd,hk⟩ := h'
    refine ⟨c*d,mul_ne_zero hc hd,?_⟩
    rw [smul_add,mul_smul,mul_smul,smul_comm c d x]
    exact N.add_mem (N.smul_mem _ hh) (N.smul_mem _ hk)
  | smul a x _ h =>
    obtain ⟨c,hc,hh⟩ := h
    obtain ⟨⟨d,s⟩,he⟩ := IsLocalization.surj (nonZeroDivisors R) a
    have he' : (s:R) • (a • x) = d • x := by
      funext j
      simp only [Pi.smul_apply,Algebra.smul_def]
      change algebraMap R K s * (a * x j) = algebraMap R K d * x j
      rw [← mul_assoc,mul_comm _ a,he]
    refine ⟨c*s,mul_ne_zero hc (nonZeroDivisors.ne_zero s.property),?_⟩
    rw [mul_smul,he',smul_comm]
    exact N.smul_mem d hh

theorem common_multiple (N : Submodule R (Row K r))
    (hN : Submodule.span K (N : Set (Row K r)) = ⊤) :
    ∃ c : R, c ≠ 0 ∧ ∀ x ∈ standards K r, c • x ∈ N := by
  classical
  have h (j : Fin r) := integral_multiple N (x := Pi.single j 1) (by rw [hN]; trivial)
  choose c hc hh using h
  refine ⟨∏ j, c j,Finset.prod_ne_zero_iff.mpr (fun j _ => hc j),?_⟩
  rintro _ ⟨j,rfl⟩
  obtain ⟨d,hd⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ j)
  rw [hd,mul_comm,mul_smul]
  exact N.smul_mem _ (hh j)

namespace Calculus

variable (D : Calculus K ι) (h : D.Regular R)

omit [IsDomain R] in
theorem base_one (i : ι) : D.base h i 1 = 0 := by
  apply IsFractionRing.injective R K
  rw [base_eq,map_one,D.one,map_zero]

variable [IsDiscreteValuationRing R] {u : R} (hu : maximalIdeal R = Ideal.span {u})
    (hd : ∀ i, D.base h i u ∈ maximalIdeal R)

include hu hd in
theorem dvd_derivative (i : ι) (x : R) : x ∣ D.base h i x := by
  have hp (a b : R) (ha : a ∣ D.base h i a) (hb : b ∣ D.base h i b) :
      a*b ∣ D.base h i (a*b) := by
    rw [D.base_product]
    exact dvd_add (mul_dvd_mul ha dvd_rfl) (mul_dvd_mul dvd_rfl hb)
  have hi : u ∣ D.base h i u := Ideal.mem_span_singleton.mp (hu ▸ hd i)
  have hk (k : ℕ) : u^k ∣ D.base h i (u^k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; exact hp _ _ ih hi
  by_cases hx : x = 0
  · subst x
    rw [zero_dvd_iff]
    apply IsFractionRing.injective R K
    rw [base_eq,map_zero,map_zero]
  obtain ⟨t,a,rfl⟩ := eq_unit_mul_pow_irreducible hx ((irreducible_iff_uniformizer u).mpr hu)
  exact hp _ _ (isUnit_iff_dvd_one.mp a.isUnit |>.trans (one_dvd _)) (hk _)

include hu hd in
theorem log_regular (i : ι) (x : K) : InRing R (D.diff i x / x) := by
  by_cases hx : x = 0
  · rw [hx,div_zero]; exact InRing.zero
  let f := algebraMap R K
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (nonZeroDivisors R) x
  obtain ⟨s,hs⟩ := D.dvd_derivative h hu hd i a
  obtain ⟨t,ht⟩ := D.dvd_derivative h hu hd i b
  have hh := congrArg (D.diff i) he
  rw [D.product,← D.base_eq h,← D.base_eq h,hs,ht,map_mul,map_mul,← he] at hh
  refine ⟨s-t,?_⟩
  rw [map_sub,eq_div_iff hx]
  apply mul_right_cancel₀ (IsFractionRing.to_map_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero b.property) : f b ≠ 0)
  linear_combination -hh

end Calculus

def enlarge (N : Submodule R (Row K r)) (c : R) : Submodule R (Row K r) :=
  N.map (((algebraMap R K c)⁻¹ • LinearMap.id : Row K r →ₗ[K] Row K r).restrictScalars R)

omit [IsDomain R] in
theorem enlarge_iff (N : Submodule R (Row K r)) {c : R} (hc : c ≠ 0) (x : Row K r) :
    x ∈ enlarge N c ↔ c • x ∈ N := by
  have h : algebraMap R K c ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hc
  rw [← IsScalarTower.algebraMap_smul K c x]
  constructor
  · rintro ⟨y,hy,he⟩
    change (algebraMap R K c)⁻¹ • y = x at he
    rwa [← he,smul_inv_smul₀ h]
  · intro hx
    exact ⟨_,hx,inv_smul_smul₀ h x⟩

variable (D : Calculus K ι) (A : ι → Matrix (Fin r) (Fin r) K) (h : D.Regular R)

def HasLattice : Prop :=
  ∃ N : Submodule R (Row K r), N.FG ∧ Submodule.span K (N : Set (Row K r)) = ⊤ ∧
    ∀ i, MapsTo (D.row A i) N N

theorem HasLattice.enlarged [IsDiscreteValuationRing R] {u : R}
    (hu : maximalIdeal R = Ideal.span {u}) (hd : ∀ i, D.base h i u ∈ maximalIdeal R)
    (hN : HasLattice (R := R) D A) :
    ∃ N : Submodule R (Row K r), N.FG ∧ standards K r ⊆ N ∧ ∀ i, MapsTo (D.row A i) N N := by
  obtain ⟨N,hn,hf,hs⟩ := hN
  obtain ⟨c,hc,ha⟩ := common_multiple N hf
  refine ⟨enlarge N c,hn.map _,fun x hx => (enlarge_iff N hc x).mpr (ha x hx),?_⟩
  intro i x hx
  have hm := (enlarge_iff N hc x).mp hx
  obtain ⟨d,hd'⟩ := D.dvd_derivative h hu hd i c
  have he : D.row A i (c • x) = D.base h i c • x + c • D.row A i x := (D.rowOps A h).leibniz i c x
  apply (enlarge_iff N hc _).mpr
  rw [eq_sub_of_add_eq' he.symm,hd',mul_comm c d,mul_smul]
  exact N.sub_mem (hs i hm) (N.smul_mem _ hm)

end SharpPeriods.Lattice