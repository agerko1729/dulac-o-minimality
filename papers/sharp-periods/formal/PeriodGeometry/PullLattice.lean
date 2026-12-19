module

public import PeriodGeometry.Twist

@[expose] public section

/-!
# Pulling back a logarithmic frame to a marked valuation

If a marked function vanishes at the valuation, logarithmic
differentiation of that function implies preservation of the
maximal ideal. Multiplicities are allowed in characteristic
zero. The logarithmic pullback of any spanning frame then
provides a finite stable lattice.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix IsDiscreteValuationRing IsLocalRing

namespace SharpPeriods.Lattice

variable {R K ι : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {r : ℕ}

namespace Calculus

variable (D : Calculus K ι) (h : D.Regular R)

theorem log_mul (i : ι) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    D.diff i (a*b)/(a*b) = D.diff i a/a + D.diff i b/b := by
  rw [D.product]
  field_simp

theorem log_pow (i : ι) {a : K} (ha : a ≠ 0) (n : ℕ) :
    D.diff i (a^n)/(a^n) = (D.diff i a/a) * n := by
  field_simp
  linear_combination D.log_power i a n

variable [IsDiscreteValuationRing R]

theorem local_marked {u t : R} (hu : maximalIdeal R = Ideal.span {u})
    (hn : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R)) (ht : t ≠ 0) (ht' : t ∈ maximalIdeal R)
    (ha : ∀ i, InRing R (D.diff i (algebraMap R K t) / algebraMap R K t)) :
    ∀ i, D.base h i u ∈ maximalIdeal R := by
  have hi := (irreducible_iff_uniformizer u).mpr hu
  obtain ⟨m,v,hv⟩ := eq_unit_mul_pow_irreducible ht hi
  have hm : m ≠ 0 := by
    intro he
    rw [hv,he,pow_zero,mul_one,mem_maximalIdeal,mem_nonunits_iff] at ht'
    exact ht' v.isUnit
  let f := algebraMap R K
  have h₁ : f (v:R) ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr v.ne_zero
  have h₂ : f u ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hi.ne_zero
  intro i
  have hb : InRing R (D.diff i (f (v:R)) / f (v:R)) :=
    InRing.of_unit_mul v.isUnit (by rw [div_mul_cancel₀ _ h₁]; exact h i _)
  have hc := (ha i).sub hb
  rw [hv,map_mul,map_pow,D.log_mul i h₁ (pow_ne_zero m h₂),D.log_pow i h₂,
    add_sub_cancel_left,← map_natCast f] at hc
  obtain ⟨b,hb⟩ := InRing.of_unit_mul (hn m hm) hc
  rw [hu,Ideal.mem_span_singleton']
  refine ⟨b,?_⟩
  apply IsFractionRing.injective R K
  rw [map_mul,hb,div_mul_cancel₀ _ h₂,D.base_eq]

end Calculus

variable (D : Calculus K ι) (A : ι → Matrix (Fin r) (Fin r) K)

/-- A frame from a logarithmic extension, in rational
coordinates. Ordinary terms can be included in the
regular matrix. Boundary terms have regular matrix
coefficients times logarithmic derivatives. -/
structure LogFrame where
  rank : ℕ
  boundary : ℕ
  param : Fin boundary → K
  rows : Fin rank → Row K r
  spans : Submodule.span K (range rows) = ⊤
  regular : ι → Matrix (Fin rank) (Fin rank) R
  residue : Fin boundary → Matrix (Fin rank) (Fin rank) R
  pulls : ∀ i a, D.row A i (rows a) = ∑ b,
    (algebraMap R K (regular i a b) +
      ∑ j, (D.diff i (param j) / param j) * algebraMap R K (residue j a b)) • rows b

theorem LogFrame.lattice [IsDiscreteValuationRing R] (h : D.Regular R)
    {u : R} (hu : maximalIdeal R = Ideal.span {u}) (hd : ∀ i, D.base h i u ∈ maximalIdeal R)
    (F : LogFrame (R := R) D A) : HasLattice (R := R) D A := by
  let W := Submodule.span R (range F.rows)
  refine ⟨W,Submodule.fg_span (finite_range _),?_,?_⟩
  · apply top_unique
    rw [← F.spans]
    exact Submodule.span_mono Submodule.subset_span
  intro i
  apply (D.rowOps A h).deriv_span le_rfl
  rintro _ ⟨a,rfl⟩
  change D.row A i (F.rows a) ∈ W
  rw [F.pulls]
  apply W.sum_mem
  intro b _
  have he : InRing R (algebraMap R K (F.regular i a b) +
      ∑ j, (D.diff i (F.param j) / F.param j) * algebraMap R K (F.residue j a b)) :=
    (InRing.map _).add (InRing.sum _ fun j _ => (D.log_regular h hu hd i _).mul (InRing.map _))
  obtain ⟨v,hv⟩ := he
  rw [← hv,IsScalarTower.algebraMap_smul]
  exact W.smul_mem _ (Submodule.subset_span (mem_range_self b))

namespace Calculus

variable (D : Calculus (FractionRing R) ι) (h : D.Regular R) {c : R}
    (A : ι → Matrix (Fin r) (Fin r) R)

theorem places_of_frames (hc : c ≠ 0) (hn : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R))
    (hp : ∀ (p : Ideal R) [p.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime p)],
      p.height = 1 → c ∈ p →
      (∃ t : R, t ≠ 0 ∧ t ∈ p ∧ ∀ i, t ∣ D.base h i t) ∧
      Nonempty (LogFrame (R := Localization.AtPrime p) D (rationalMatrix c A))) :
    D.Places (rationalMatrix c A) h := by
  intro p _ _ h₁
  let T := Localization.AtPrime p
  let F := FractionRing R
  let g := algebraMap R T
  let f := algebraMap R F
  by_cases hcp : c ∈ p
  · obtain ⟨⟨t,ht,htp,hd⟩,⟨L⟩⟩ := hp p h₁ hcp
    obtain ⟨u,hu⟩ := exists_irreducible T
    have h' := D.regular_local h p
    have hh := (irreducible_iff_uniformizer u).mp hu
    have hu' : ∀ i, D.base h' i u ∈ maximalIdeal T := by
      have ht' : f t ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr ht
      have ht'' : g t ≠ 0 := fun he => ht' (by
        rw [IsScalarTower.algebraMap_apply R T F,he,map_zero])
      apply D.local_marked h' hh (fun n hx => by rw [← map_natCast g]; exact (hn n hx).map g)
        ht'' ((IsLocalization.AtPrime.to_map_mem_maximal_iff T p _).mpr htp)
      intro i
      obtain ⟨y,hy⟩ := hd i
      rw [← IsScalarTower.algebraMap_apply,← D.base_eq h,hy,map_mul,mul_div_cancel_left₀ _ ht']
      exact (InRing.map y).tower T
    exact Or.inr ⟨u,hh,hu',HasLattice.enlarged D _ h' hh hu' (LogFrame.lattice D _ h' hh hu' L)⟩
  · left
    intro i a b
    apply InRing.of_unit_mul ((IsLocalization.AtPrime.isUnit_to_map_iff T p c).mpr hcp)
    rw [← IsScalarTower.algebraMap_apply,mul_comm,← rationalMatrix_eq hc]
    exact (InRing.map _).tower T

end Calculus

end SharpPeriods.Lattice