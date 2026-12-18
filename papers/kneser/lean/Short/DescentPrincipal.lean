import AbelFormalization.TerminalGlobalStirling

/-! A homogeneous fixed polynomial generates a homogeneous invariant ideal. -/

noncomputable section
open MvPolynomial AbelFormalization

namespace Short.Descent

variable {R σ B K : Type*} [CommRing R]

lemma component_mem_principal (w : σ → B →₀ ℕ) {p : MvPolynomial σ R}
    {d : B →₀ ℕ} (hd : IsWeightedHomogeneous w p d)
    {q : MvPolynomial σ R} (hq : q ∈ Ideal.span {p}) (e : B →₀ ℕ) :
    weightedHomogeneousComponent w e q ∈ Ideal.span {p} := by
  classical
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
  clear hq
  induction r using MvPolynomial.induction_on' with
  | monomial a c =>
    have h : IsWeightedHomogeneous w (p * monomial a c) (d + Finsupp.weight w a) :=
      hd.mul (isWeightedHomogeneous_monomial w a c rfl)
    by_cases he : e = d + Finsupp.weight w a
    · rw [he, h.weightedHomogeneousComponent_same]
      exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
    · rw [h.weightedHomogeneousComponent_ne e he]
      exact (Ideal.span {p}).zero_mem
  | add r s hr hs =>
    rw [mul_add, map_add]
    exact (Ideal.span {p}).add_mem hr hs

theorem homogeneous_span (d : B → ℕ) {p : CentralPolynomial R B d K}
    {e : B →₀ ℕ} (he : IsWeightedHomogeneous (terminalGlobalWeight B d K) p e) :
    IsTerminalMultigradedIdeal R B d K (Ideal.span {p}) :=
  fun _ hq a => component_mem_principal _ he hq a

theorem fixed_span (d : B → ℕ) {p : CentralPolynomial R B d K}
    (he : terminalGlobalStirlingEquiv R B d K p = p) :
    IsTerminalGlobalStirlingInvariant R B d K (Ideal.span {p}) := by
  intro q hq
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
  rw [map_mul, he]
  exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩

lemma X_mul_cancel_zero (x : σ) (p : MvPolynomial σ R) (he : X x * p = 0) :
    p = 0 := by
  ext a
  have h := congrArg (fun q : MvPolynomial σ R => q.coeff (Finsupp.single x 1 + a)) he
  simpa using h

lemma prod_X_mul_cancel_zero (U : Finset B) (x : B → σ) (p : MvPolynomial σ R)
    (he : (∏ i ∈ U, X (x i)) * p = 0) : p = 0 := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using he
  | insert i U hi ih =>
      rw [Finset.prod_insert hi, mul_assoc] at he
      exact ih (X_mul_cancel_zero _ _ he)

lemma prod_X_pow_mul_cancel_zero (U : Finset B) (x : B → σ)
    (k : ℕ) (p : MvPolynomial σ R) (he : (∏ i ∈ U, X (x i)) ^ k * p = 0) : p = 0 := by
  induction k with
  | zero => simpa using he
  | succ k ih =>
      rw [pow_succ', mul_assoc] at he
      exact ih (prod_X_mul_cancel_zero _ _ _ he)

end Short.Descent
