import Short.DescentCarry
import Short.DescentPrincipal
import AbelFormalization.TerminalLocalizationCertificate

/-!
# A first-derivative monomial in the invariant polynomial's ideal

Apply Chernikov's Lie elimination to the principal ideal. Multiplication
by an indeterminate is injective even when the coefficients have zero
divisors. Thus the localized ideal is nonzero, and its coefficient
contraction supplies a nonzero constant after clearing denominators.
-/

noncomputable section
open MvPolynomial AbelFormalization
open scoped Pointwise

namespace Short.Descent

variable {R : Type*} [CommRing R] {h : ℕ} (d : Fin h → ℕ)

theorem firstProduct_eq :
    firstProduct R d = terminalFirstDerivativeProduct R Empty h d :=
  (terminalFirstDerivativeProduct_eq_prod R Empty h d).symm

abbrev loc := terminalMultiblockLocalizationHom R Empty h d

lemma clear_one (I : Ideal (Jets R d)) (p : Jets R d)
    (hp : loc d p ∈ I.map (loc d)) :
    ∃ k : ℕ, firstProduct R d ^ k * p ∈ I := by
  have hle : (Ideal.span {p}).map (loc d) ≤ I.map (loc d) :=
    Ideal.map_le_iff_le_comap.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hp)
  obtain ⟨k, hk⟩ := exists_common_firstDerivativeProduct_pow_smul_le R Empty h d
    (Ideal.span {p}) I (Submodule.fg_span_singleton p) hle
  rw [← firstProduct_eq d] at hk
  exact ⟨k, hk (Submodule.smul_mem_pointwise_smul p (firstProduct R d ^ k)
    (Ideal.span {p}) (Ideal.subset_span (Set.mem_singleton p)))⟩

lemma localized_ne_bot {I : Ideal (Jets R d)} {p : Jets R d}
    (hp : p ∈ I) (hne : p ≠ 0) : I.map (loc d) ≠ ⊥ := by
  intro hz
  have hm : loc d p ∈ (⊥ : Ideal (Jets R d)).map (loc d) := by
    rw [Ideal.map_bot, ← hz]
    exact Ideal.mem_map_of_mem _ hp
  obtain ⟨k, hk⟩ := clear_one d ⊥ p hm
  apply hne
  exact prod_X_pow_mul_cancel_zero Finset.univ _ k p hk

/-- The Lie calculation may be applied to a single invariant polynomial
even if the containing ideal is neither homogeneous nor invariant. -/
theorem fixed_point_certificate [Algebra ℚ R] {I : Ideal (Jets R d)} {p : Jets R d}
    (hp : p ∈ I) (hne : p ≠ 0)
    (hfix : terminalGlobalStirlingEquiv R (Fin h) (size d) Empty p = p)
    {a : TerminalMultidegree (Fin h)}
    (hhom : IsWeightedHomogeneous (terminalGlobalWeight (Fin h) (size d) Empty) p a) :
    ∃ c : R, c ≠ 0 ∧ ∃ k : ℕ, C c * firstProduct R d ^ k ∈ I := by
  let J : Ideal (Jets R d) := Ideal.span {p}
  have hle : J ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr hp
  have hJ : J.map (loc d) ≠ ⊥ :=
    localized_ne_bot d (Ideal.subset_span (Set.mem_singleton p)) hne
  let L := terminalMultiblockRetainedContraction R Empty h d (J.map (loc d))
  have he : J.map (loc d) = L.map (terminalMultiblockRetainedCoefficientHom R Empty h d) :=
    terminalGlobalStirlingInvariant_multiblockElimination R Empty h d J
      (homogeneous_span (size d) hhom) (fixed_span (size d) hfix)
  have hL : L ≠ ⊥ := fun hz => hJ (by rw [he, hz, Ideal.map_bot])
  obtain ⟨q, hq, hqn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  let c := q.coeff 0
  have eq : q = C c := q.eq_C_of_isEmpty
  have hc : c ≠ 0 := fun hz => hqn (by rw [eq, hz, map_zero])
  rw [eq] at hq
  have hm : loc d (C c) ∈ J.map (loc d) := by
    rw [loc, terminalMultiblockLocalizationHom_C]
    exact hq
  obtain ⟨k, hk⟩ := clear_one d J (C c) hm
  rw [mul_comm] at hk
  exact ⟨c, hc, k, hle hk⟩

end Short.Descent
