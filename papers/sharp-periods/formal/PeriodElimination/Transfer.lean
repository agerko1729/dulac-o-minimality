module

public import PeriodHeight.Operations
public import SharpLN.VerticalPolynomial

@[expose] public section

/-!
# Integer coefficient bounds through separation and renaming of variables
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Elimination

open scoped BigOperators

open SharpLN.Delineation SharpPeriods.Height Finset MvPolynomial SharpLN.Polynomial

variable {m n t : ℕ}

theorem mass_monomial (a : Fin n →₀ ℕ) (c : ℝ) : mass (monomial a c) = |c| := by
  simp [mass,map_monomial,Real.norm_eq_abs]

theorem transfer (L : Base (Fin n) →+ Base (Fin m))
    (hL : ∀ a c, L (monomial a c) = 0 ∨ ∃ b, L (monomial a c) = monomial b c)
    {p : Base (Fin n)} (hp : Bound p t) : Bound (L p) t := by
  classical
  constructor
  · rw [p.as_sum,map_sum]
    apply Subring.sum_mem
    intro i _
    rcases hL i (p.coeff i) with hz | ⟨b,he⟩
    · rw [hz]
      exact (integralRing m).zero_mem
    obtain ⟨z,hz,_⟩ := hp.coefficient i
    rw [he,hz]
    exact ⟨monomial b z,by simp⟩
  · refine le_trans ?_ hp.le
    conv_lhs => rw [mass,p.as_sum,map_sum,map_sum]
    refine (norm₁_sum_le ..).trans ?_
    rw [mass_eq]
    refine Finset.sum_le_sum fun a _ => ?_
    change mass (L (monomial a (p.coeff a))) ≤ _
    rcases hL a (p.coeff a) with hz | ⟨b,he⟩
    · simp [hz,mass]
    · rw [he,mass_monomial]

theorem rename_bound (f : Fin n → Fin m) {p : Base (Fin n)} (hp : Bound p t) :
    Bound (rename f p) t :=
  transfer (rename f).toRingHom.toAddMonoidHom
    (fun a c => .inr ⟨_,rename_monomial f a c⟩) hp

def slice (n j : ℕ) : Base (Fin (n+1)) →+ Base (Fin n) where
  toFun p := (separate p).coeff j
  map_zero' := by simp [separate]
  map_add' p q := by simp [separate]

theorem slice_monomial (a : Fin (n+1) →₀ ℕ) (c : ℝ) (j : ℕ) :
    slice n j (monomial a c) = 0 ∨ ∃ b, slice n j (monomial a c) = monomial b c := by
  change (separate (monomial a c)).coeff j = 0 ∨ ∃ b, (separate (monomial a c)).coeff j = monomial b c
  simp only [separate,rename_monomial,optionEquivLeft_monomial,Polynomial.coeff_monomial]
  split
  · exact .inr ⟨_,rfl⟩
  · exact .inl rfl

theorem slice_bound {p : Base (Fin (n+1))} (hp : Bound p t) (j : ℕ) :
    Bound ((separate p).coeff j) t := transfer (slice n j) (fun a c => slice_monomial a c j) hp

theorem pow_bound {p : Base (Fin n)} (hp : Bound p t) (k : ℕ) : Bound (p^k) (t^k) := by
  induction k with
  | zero => simpa using Bound.one (n := n)
  | succ k ih => simpa only [pow_succ] using ih.mul hp

end SharpPeriods.Elimination
