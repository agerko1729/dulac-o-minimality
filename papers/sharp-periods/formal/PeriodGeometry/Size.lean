module

public import PeriodGeometry.Raw
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import PeriodGeometry.ImplicitChain

@[expose] public section

/-!
# Degree and coefficient estimates for implicit charts

One integer bounds both total degree and coefficient one-norm.
These estimates do not depend on the number of monomials.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN SharpLN.Polynomial SharpPeriods.Boxes MvPolynomial

namespace SharpPeriods.AlgebraicChart

variable {n m K T : ℕ}

def Size (p : CPoly n) (K : ℕ) : Prop := p.totalDegree ≤ K ∧ norm₁ p ≤ K

namespace Size

variable {p q : CPoly n}

theorem mono (h : Size p K) (hk : K ≤ T) : Size p T := ⟨h.1.trans hk,h.2.trans (Nat.cast_le.mpr hk)⟩

theorem zero : Size (0 : CPoly n) K := by simp [Size]

theorem one : Size (1 : CPoly n) 1 := by simp [Size]

theorem var (j : Fin n) : Size (X j) 1 := by simp [Size]

theorem const {z : ℂ} (hz : ‖z‖ ≤ K) : Size (C z : CPoly n) K := by simpa [Size] using hz

theorem add (h : Size p K) (h' : Size q T) : Size (p+q) (K+T) := by
  refine ⟨(totalDegree_add ..).trans (max_le (h.1.trans (Nat.le_add_right ..))
    (h'.1.trans (Nat.le_add_left ..))),?_⟩
  simpa only [Nat.cast_add] using (norm₁_add_le p q).trans (add_le_add h.2 h'.2)

def product (K T : ℕ) := K+T+K*T

theorem mul (h : Size p K) (h' : Size q T) : Size (p*q) (product K T) := by
  refine ⟨((totalDegree_mul ..).trans (Nat.add_le_add h.1 h'.1)).trans (Nat.le_add_right ..),?_⟩
  have hn : norm₁ (p*q) ≤ (K*T : ℕ) := by
    rw [Nat.cast_mul]
    exact (norm₁_mul_le ..).trans (mul_le_mul h.2 h'.2 (norm₁_nonneg _) (Nat.cast_nonneg _))
  exact hn.trans (Nat.cast_le.mpr (Nat.le_add_left ..))

theorem neg (h : Size p K) : Size (-p) K := by
  have he : -p = C (-1 : ℂ)*p := by simp
  rw [he]
  exact ⟨(totalDegree_mul ..).trans (by simpa only [totalDegree_C,zero_add] using h.1),
    (norm₁_mul_le ..).trans (by simpa only [norm₁_C,norm_neg,norm_one,one_mul] using h.2)⟩

theorem rename (h : Size p K) (f : Fin n → Fin m) : Size (MvPolynomial.rename f p) K := by
  refine ⟨(totalDegree_rename_le ..).trans h.1,le_trans ?_ h.2⟩
  rw [rename_eq_aeval]
  change norm₁ (p.eval₂ C (X ∘ f)) ≤ norm₁ p
  simpa only [one_pow,mul_one] using norm₁_subst_le p (X ∘ f) (L := 1) le_rfl (by simp)

theorem sum {ι : Type*} [Fintype ι] {f : ι → CPoly n} (h : ∀ i, Size (f i) K) :
    Size (∑ i, f i) ((Fintype.card ι+1)*K) := by
  have hk : K ≤ (Fintype.card ι+1)*K := by simp [Nat.add_mul]
  refine ⟨totalDegree_finsetSum_le (fun i _ => (h i).1.trans hk),?_⟩
  have hn : norm₁ (∑ i, f i) ≤ (Fintype.card ι*K : ℕ) := by
    refine (norm₁_sum_le ..).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)
  exact hn.trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega)))

theorem sum_fin {f : Fin m → CPoly n} (h : ∀ i, Size (f i) K) :
    Size (∑ i, f i) ((m+1)*K) := by simpa only [Fintype.card_fin] using sum h

def power (m K : ℕ) := m*K+K^m

theorem prod {f : Fin m → CPoly n} (h : ∀ i, Size (f i) K) :
    Size (∏ i, f i) (power m K) := by
  constructor
  · have hd : (∏ i, f i).totalDegree ≤ m*K := by
      refine (totalDegree_finsetProd ..).trans ?_
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
    exact hd.trans (Nat.le_add_right ..)
  · have hn : norm₁ (∏ i, f i) ≤ (K^m : ℕ) := by
      refine (norm₁_prod_le ..).trans ?_
      simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm₁_nonneg (f i)) (fun i _ => (h i).2)
    exact hn.trans (Nat.cast_le.mpr (Nat.le_add_left ..))

theorem pow (h : Size p K) (t : ℕ) : Size (p^t) (power t K) := by
  simpa using prod (fun _ : Fin t => h)

private theorem partial_degree (i : Fin n) (p : CPoly n) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  apply Finset.sup_le
  intro s hs
  have hc := mem_support_iff.mp hs
  rw [coeff_pderiv] at hc
  have ht := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hc))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at ht
  exact (Nat.le_add_right _ _).trans ht

theorem norm_partial (i : Fin n) (p : CPoly n) :
    norm₁ (pderiv i p) ≤ p.totalDegree * norm₁ p := by
  conv_lhs => rw [as_sum p, map_sum]
  refine (norm₁_sum_le _ _).trans ?_
  rw [norm₁,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  rw [pderiv_monomial,norm₁_monomial,norm_mul,Complex.norm_natCast,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((le_degreeOf_of_mem_support i hd).trans (degreeOf_le_totalDegree p i))) (norm_nonneg _)

def diff (K : ℕ) := K+K*K

theorem deriv (h : Size p K) (i : Fin n) : Size (pderiv i p) (diff K) := by
  refine ⟨((partial_degree ..).trans h.1).trans (Nat.le_add_right ..),?_⟩
  have hn : norm₁ (pderiv i p) ≤ (K*K : ℕ) := by
    rw [Nat.cast_mul]
    exact (norm_partial ..).trans (mul_le_mul (Nat.cast_le.mpr h.1) h.2 (norm₁_nonneg _) (Nat.cast_nonneg _))
  exact hn.trans (Nat.cast_le.mpr (Nat.le_add_left ..))

end Size

end SharpPeriods.AlgebraicChart

end

/-!
## Cost of the Cramer rules

The size bounds are built from the size of the square system
and the total degrees and coefficient norms of its polynomials.
They use no data about the selected branch.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN SharpLN.Polynomial SharpPeriods.Boxes MvPolynomial

namespace SharpPeriods.AlgebraicChart

variable {n m K : ℕ}

namespace Size

def minorCap (m K : ℕ) := (m.factorial+1)*power m (K+1)

variable {A : Matrix (Fin m) (Fin m) (CPoly n)}

private theorem det_le (h : ∀ i j, Size (A i j) (K+1)) : Size A.det (minorCap m K) := by
  rw [Matrix.det_apply]
  have hf (σ : Equiv.Perm (Fin m)) :
      Size (Equiv.Perm.sign σ • ∏ i, A (σ i) i) (power m (K+1)) := by
    have hh := prod fun i => h (σ i) i
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simpa [hs] using hh
    · simpa [hs] using hh.neg
  simpa only [minorCap,Fintype.card_perm,Fintype.card_fin] using sum hf

theorem det (h : ∀ i j, Size (A i j) K) : Size A.det (minorCap m K) :=
  det_le fun i j => (h i j).mono (Nat.le_add_right ..)

theorem adjugate (h : ∀ i j, Size (A i j) K) (i j : Fin m) :
    Size (A.adjugate i j) (minorCap m K) := by
  rw [Matrix.adjugate_apply]
  apply det_le
  intro a b
  by_cases h₁ : a = j
  · subst a
    rw [Matrix.updateRow_self]
    by_cases h₂ : b = i
    · subst b; rw [Pi.single_eq_same]; exact one.mono (by omega)
    · rw [Pi.single_eq_of_ne h₂]; exact zero
  · rw [Matrix.updateRow_ne h₁]
    exact (h a b).mono (Nat.le_add_right ..)

end Size

namespace Selector

open Size

variable {U : Set (Space n)} (P : Selector n m U)

def small (K : ℕ) : Prop := ∀ i, Size (P.equations i) K ∧ Size (P.target i) K

def jacCap (m K : ℕ) := minorCap m (diff K)

def firstCap (m K : ℕ) := product 1 ((m+1)*product (jacCap m K) (diff K))

def lastCap (m K : ℕ) := product (power 2 1) ((m+1)*product (diff (jacCap m K)) (firstCap m K))

def cap (m K : ℕ) := firstCap m K + lastCap m K

theorem first_size (hk : P.small K) (i : Fin m) (j : Fin n) :
    Size (P.ruleFirst i j) (firstCap m K) := by
  have h (i j) : Size (jacobian P.equations i j) (diff K) := (hk i).1.deriv j
  unfold ruleFirst firstCap
  refine (Size.var _).mul (Size.sum_fin fun t => ?_)
  exact ((Size.adjugate h i t).rename _).mul (((hk t).2.deriv j).rename _)

theorem last_size (hk : P.small K) (j : Fin n) : Size (P.ruleLast j) (lastCap m K) := by
  have h (i j) : Size (jacobian P.equations i j) (diff K) := (hk i).1.deriv j
  have he : Size P.detPoly (jacCap m K) := Size.det h
  unfold ruleLast lastCap
  refine ((Size.var _).pow 2).neg.mul (Size.sum_fin fun t => ?_)
  exact ((he.deriv t).rename _).mul (P.first_size hk t j)

theorem rule_size (hk : P.small K) (i : Fin (m+1)) (j : Fin n) :
    Size (P.chain.rule i j) (cap m K) := by
  refine Fin.lastCases ?_ (fun t => ?_) i
  · simpa only [chain,Fin.snoc_last,cap] using (P.last_size hk j).mono (Nat.le_add_left _ (firstCap m K))
  · simpa only [chain,Fin.snoc_castSucc,cap] using (P.first_size hk t j).mono (Nat.le_add_right _ (lastCap m K))

end Selector

end SharpPeriods.AlgebraicChart

end

/-!
## A uniformly bounded complex system

On a polydisc one can use the same bounds for every nonsingular
selected branch with the given determinant and value estimates.
-/

noncomputable section

set_option autoImplicit false

open Set SharpLN.LN SharpLN.Polynomial SharpPeriods.Boxes MvPolynomial

namespace SharpPeriods.AlgebraicChart

variable {n m s K M : ℕ} {U : Set (Space n)} {R : ℝ}

namespace Chain

variable (C : Chain n m U)

def Small (K : ℕ) : Prop := ∀ i j, Size (C.rule i j) K

def Bounded (R : ℝ) (M : ℕ) : Prop := ∀ z ∈ polydisc n R, ∀ i, ‖C.value z i‖ ≤ M

def degreeCap (K : ℕ) := Size.product 1 K

def weightCap (m K M : ℕ) := M + m*degreeCap K

theorem mixed_size (h : C.Small K) (i : Fin m) (j : Fin n) :
    Size (C.ruleMix s i j) (degreeCap K) := by
  unfold ruleMix degreeCap
  apply Size.mul _ (h i j)
  split
  · exact Size.var _
  · exact Size.one

def controlledSystem (hs : s ≤ n) (hu : polydisc n R ⊆ U) (hc : C.Small K) (hm : C.Bounded R M) :
    ComplexSystem n m s (degreeCap K) (weightCap m K M) R where
  euler := hs
  value := C.value
  analytic _ hx i := C.entry i (hu hx)
  bound x hx i := (hm x hx i).trans (Nat.cast_le.mpr (Nat.le_add_right ..))
  rule := C.ruleMix s
  degree i j := (C.mixed_size hc i j).1
  norm j := by
    have h : ∑ i, norm₁ (C.ruleMix s i j) ≤ (m*degreeCap K : ℕ) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (C.mixed_size (s := s) hc i j).2)
    exact h.trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  eqn _ hx i j := C.eval_mix s (hu hx) i j

end Chain

namespace Selector

variable (P : Selector n m U)

def degreeCap (m K : ℕ) := Chain.degreeCap (cap m K)

def weightCap (m K M : ℕ) := Chain.weightCap (m+1) (cap m K) M

def bounded (R : ℝ) (M : ℕ) : Prop :=
  ∀ x ∈ polydisc n R, (∀ i, ‖P.value x i‖ ≤ M) ∧ ‖(P.determinant x)⁻¹‖ ≤ M

theorem chain_bound (hb : P.bounded R M) : P.chain.Bounded R M := by
  intro x hx i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simpa only [chain,entries,Fin.snoc_last] using (hb x hx).2
  · simpa only [chain,entries,Fin.snoc_castSucc] using (hb x hx).1 k

def controlledSystem (hs : s ≤ n) (hu : polydisc n R ⊆ U) (hc : P.small K) (hm : P.bounded R M) :
    ComplexSystem n (m+1) s (degreeCap m K) (weightCap m K M) R :=
  P.chain.controlledSystem hs hu (P.rule_size hc) (P.chain_bound hm)

end Selector

end SharpPeriods.AlgebraicChart