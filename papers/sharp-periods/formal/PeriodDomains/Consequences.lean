module

public import PeriodDomains.Branches
public import PeriodFiltration

@[expose] public section

/-!
# Multiple templates and polynomial zeros

Each branch has its own positive sign budget, independent of
the common template format. Summing these budgets gives the
bound of §4.7 for their union.
-/

set_option autoImplicit false

noncomputable section

open Set SharpLN SharpLN.LN SharpLN.Filtration
open SharpLN.SmoothSA (Pol)

namespace SharpPeriods.Boxes

variable {b a m n N A F D d : ℕ} {ι : Type*}

private theorem power_sum (s : Finset ι) (f : ι → ℕ) {r : ℕ} (hr : r ≠ 0) :
    ∑ i ∈ s, (f i)^r ≤ (∑ i ∈ s, f i)^r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Nat.add_le_add_left ih _).trans (pow_add_pow_le (by omega) (by omega) hr)

/-- The degree in the analytic filtration depends on the sum
of the input degrees and the maximum dimensions and format. -/
theorem combined_cost (s : Finset ι) (X : ι → Set (RealSpace n)) (f d k : ι → ℕ)
    (hn : n ≤ A) (ha : ∀ i ∈ s, f i ≤ A) (hd : ∀ i ∈ s, 1 ≤ d i)
    (hk : ∀ i ∈ s, k i ≤ N)
    (hx : ∀ i ∈ s, Psi n (X i) (f i) ((f i+3) * (d i+f i+2)^cadExponent (k i))) :
    Psi n (⋃ i ∈ s, X i) A ((A+3) * ((A+3) * ∑ i ∈ s, d i)^cadExponent N) := by
  let r := cadExponent N
  have hr : 0 < r := by unfold r cadExponent; positivity
  let v := fun i => (A+3)*d i
  have hc (i) (hi : i ∈ s) : Psi n (X i) A ((A+3) * (v i)^r) := by
    have hi' := hd i hi
    have hf := ha i hi
    have hbase : d i + f i + 2 ≤ v i := by
      have := Nat.mul_le_mul_left (A+2) hi'
      unfold v
      nlinarith
    have hexp : cadExponent (k i) ≤ r := by
      unfold r cadExponent
      exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (hk i hi) 2)
    exact (hx i hi).enlarge hf (Nat.mul_le_mul (by omega)
      ((Nat.pow_le_pow_right (by omega) hexp).trans (Nat.pow_le_pow_left hbase _)))
  refine (union_cost s X _ hn hc).enlarge le_rfl ?_
  rw [← Finset.mul_sum, Finset.mul_sum s d]
  exact Nat.mul_le_mul_left _ (power_sum s v hr.ne')

/-- The original degree scale adds the individual degrees
and takes the maximum format. -/
theorem combined_sharp {L B : Assignment} {G : ℕ → ℕ} (h : Reduct.Sharp L B G)
    (s : Finset ι) (X : ι → Set (RealSpace n)) (f d : ι → ℕ) (hs : s.Nonempty)
    (hx : ∀ i ∈ s, B n (X i) (f i) (d i)) :
    B n (⋃ i ∈ s, X i) (s.sup f) (∑ i ∈ s, d i) := by
  obtain ⟨i, hi⟩ := hs
  apply h.closed
  refine union_cost s X d ((h.arity _ _ _ _ (hx i hi)).trans (Finset.le_sup hi)) ?_
  exact fun j hj => (Cost.atom (hx j hj)).enlarge (Finset.le_sup hj) le_rfl

/-- Pull a polynomial zero test back along the branch, then
discard the slot and value coordinates. -/
def polynomialZeros (U : Set (RealSpace (b+a))) (P : RealSpace (b+a) → RealSpace m)
    (p : Pol (b+m)) : Set (RealSpace b) :=
  {t | ∃ c : RealSpace a, Fin.append t c ∈ U ∧ MvPolynomial.eval (Fin.append t (P (Fin.append t c))) p = 0}

theorem polynomialZeros_eq (U : Set (RealSpace (b+a))) (P : RealSpace (b+a) → RealSpace m)
    (p : Pol (b+m)) :
    polynomialZeros U P p = initial '' (branchGraph U (fun z v => v = P z) ∩ zeros p) := by
  ext t
  constructor
  · rintro ⟨c, hc, hv⟩
    refine ⟨Fin.append t (P (Fin.append t c)), ⟨⟨c, ?_⟩, hv⟩, initial_append _ _⟩
    rw [initial_append, suffix_append]
    exact ⟨hc, rfl⟩
  · rintro ⟨z, ⟨⟨c, hc, he⟩, hp⟩, rfl⟩
    refine ⟨c, hc, ?_⟩
    change suffix z = P (Fin.append (initial z) c) at he
    rw [← he, append_split]
    exact hp

/-- The zero-set estimate also holds for higher-dimensional
parameter spaces. This counts actual connected components. -/
theorem polynomial_zero_bound {L B : Assignment} {G : ℕ → ℕ} (h : Reduct.Sharp L B G)
    {U : Set (RealSpace (b+a))} {P : RealSpace (b+a) → RealSpace m}
    (hx : B (b+m) (branchGraph U (fun z v => v = P z)) F D) (p : Pol (b+m)) (hp : p.totalDegree ≤ d) :
    b₀ (polynomialZeros U P p) ≤ (↑((D+d+2)^G F) : ℕ∞) := by
  have hn := h.arity _ _ _ _ hx
  have hc := (Cost.atom hx).inter (Cost.poly p)
  rw [polynomialZeros_eq]
  apply h.components
  apply h.closed
  apply Formula.project_many
  exact hc.enlarge (by omega) (by omega)

end SharpPeriods.Boxes
