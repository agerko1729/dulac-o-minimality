module

public import PeriodGeometry.DualRows
public import PeriodGeometry.Hull
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Row and column covariant derivatives over a fraction field

A derivation preserving the coefficient ring acts on rational
rows by adding the connection matrix on the right. On
columns the dual equation has the opposite sign.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix

namespace SharpPeriods.Lattice

variable {R K ι : Type*} [CommRing R] [Field K] [Algebra R K] {r : ℕ}

/-- Additive derivations of the rational function field. -/
structure Calculus (K ι : Type*) [Field K] where
  diff : ι → K →+ K
  product : ∀ i x y, diff i (x*y) = diff i x*y + x*diff i y

namespace Calculus

variable (D : Calculus K ι)

def Regular (R : Type*) [CommRing R] [Algebra R K] : Prop :=
  ∀ i a, InRing R (D.diff i (algebraMap R K a))

def base (h : D.Regular R) (i : ι) (a : R) := (h i a).choose

theorem base_eq (h : D.Regular R) (i : ι) (a : R) :
    algebraMap R K (D.base h i a) = D.diff i (algebraMap R K a) := (h i a).choose_spec

theorem base_product [IsFractionRing R K] (h : D.Regular R) (i : ι) (a b : R) :
    D.base h i (a*b) = D.base h i a * b + a * D.base h i b := by
  apply IsFractionRing.injective R K
  simp only [map_mul,map_add,base_eq,D.product]

theorem regular_value (h : D.Regular R) (i : ι) {x : K} (hx : InRing R x) : InRing R (D.diff i x) := by
  obtain ⟨a,rfl⟩ := hx
  exact h i a

theorem one (i : ι) : D.diff i 1 = 0 := by
  have he := D.product i 1 1
  simp only [one_mul,mul_one] at he
  exact add_eq_left.mp he.symm

def vector (i : ι) : Row K r →+ Row K r where
  toFun x a := D.diff i (x a)
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem dot (i : ι) (x y : Row K r) :
    D.diff i (x ⬝ᵥ y) = D.vector i x ⬝ᵥ y + x ⬝ᵥ D.vector i y := by
  simp only [dotProduct,map_sum,D.product,Finset.sum_add_distrib]
  rfl

theorem vector_smul (h : D.Regular R) (i : ι) (a : R) (x : Row K r) :
    D.vector i (a • x) = D.base h i a • x + a • D.vector i x := by
  funext t
  change D.diff i (a • x t) = D.base h i a • x t + a • D.diff i (x t)
  rw [Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,D.base_eq,D.product]

variable (A : ι → Matrix (Fin r) (Fin r) K)

def row (i : ι) : Row K r →+ Row K r where
  toFun x := D.vector i x + x ᵥ* A i
  map_zero' := by simp
  map_add' x y := by rw [map_add,add_vecMul]; abel

def column (i : ι) : Row K r →+ Row K r where
  toFun x := D.vector i x - A i *ᵥ x
  map_zero' := by simp
  map_add' x y := by rw [map_add,mulVec_add]; abel

def rowOps (h : D.Regular R) : Operators R (Row K r) ι where
  op := D.row A
  δ := D.base h
  leibniz i a x := by
    change D.vector i (a • x) + (a • x) ᵥ* A i = D.base h i a • x + a • (D.vector i x + x ᵥ* A i)
    rw [D.vector_smul h,smul_vecMul,smul_add,add_assoc]

def columnOps (h : D.Regular R) : Operators R (Row K r) ι where
  op := D.column A
  δ := D.base h
  leibniz i a x := by
    change D.vector i (a • x) - A i *ᵥ (a • x) = D.base h i a • x + a • (D.vector i x - A i *ᵥ x)
    rw [D.vector_smul h,mulVec_smul,smul_sub,add_sub_assoc]

theorem dual (h : D.Regular R) : (D.rowOps A h).Dual (D.columnOps A h) := by
  intro i x y hx
  change InRing R ((D.vector i x + x ᵥ* A i) ⬝ᵥ y + x ⬝ᵥ (D.vector i y - A i *ᵥ y))
  have hd := D.regular_value h i hx
  rw [D.dot] at hd
  rw [add_dotProduct,dotProduct_sub,dotProduct_mulVec]
  convert hd using 1
  abel

theorem local_of_parameter [IsLocalRing R] [IsFractionRing R K] (h : D.Regular R) {u : R}
    (hu : IsLocalRing.maximalIdeal R = Ideal.span {u})
    (hd : ∀ i, D.base h i u ∈ IsLocalRing.maximalIdeal R) : (D.rowOps A h).Local := by
  intro i x hx
  rw [hu] at hx
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton'.mp hx
  change D.base h i (a*u) ∈ IsLocalRing.maximalIdeal R
  rw [D.base_product]
  have hi : u ∈ IsLocalRing.maximalIdeal R := by rw [hu]; exact Ideal.subset_span (mem_singleton _)
  exact (IsLocalRing.maximalIdeal R).add_mem ((IsLocalRing.maximalIdeal R).mul_mem_left _ hi)
    ((IsLocalRing.maximalIdeal R).mul_mem_left _ (hd i))

end Calculus

end SharpPeriods.Lattice

end

/-!
## Regularity under localization

A rational derivation preserving the domain also preserves
every prime localization. At ordinary primes the standard
lattice is already stable. At marked primes a uniformizer
with regular logarithmic derivatives suffices to preserve
the maximal ideal.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix

namespace SharpPeriods.Lattice

variable {R K ι : Type*} [CommRing R] [Field K] [Algebra R K] {r : ℕ}

theorem InRing.of_unit_mul {u : R} (hu : IsUnit u) {x : K} (he : InRing R (x*algebraMap R K u)) : InRing R x := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  have h := he.mul (InRing.map v)
  rwa [mul_assoc,← map_mul,hv,map_one,mul_one] at h

theorem span_standards : Submodule.span R (standards K r) = cleared R 1 := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩ j
    simp only [one_mul,Pi.single_apply]
    split
    · exact ⟨1,map_one _⟩
    · exact InRing.zero
  · intro x hx
    choose c hc using (show ∀ i, InRing R (1*x i) from hx)
    have he : ∑ i, c i • (Pi.single i 1 : Row K r) = x := by
      funext j
      simp only [Finset.sum_apply,Pi.smul_apply]
      simp only [Algebra.smul_def,Pi.single_apply,mul_ite,
        mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,hc,one_mul]
    rw [← he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

namespace Calculus

variable (D : Calculus K ι) (A : ι → Matrix (Fin r) (Fin r) K)

theorem acts_standard (i : ι) (a : Fin r) : D.row A i (Pi.single a 1) = A i a := by
  have h : D.vector i (Pi.single a 1) = (0 : Row K r) := by
    funext k
    change D.diff i ((Pi.single a 1 : Row K r) k) = 0
    rw [Pi.single_apply]
    split
    · exact D.one i
    · exact map_zero _
  change D.vector i (Pi.single a 1) + (Pi.single a 1) ᵥ* A i = _
  rw [h,zero_add]
  ext k
  exact single_one_dotProduct _ _

theorem ordinary_stable (hd : D.Regular R) (ha : ∀ i t q, InRing R (A i t q)) :
    (D.rowOps A hd).Stable (Submodule.span R (standards K r)) := by
  intro i
  apply (D.rowOps A hd).deriv_span le_rfl
  rintro _ ⟨a,rfl⟩
  rw [span_standards]
  change D.row A i (Pi.single a 1) ∈ cleared R 1
  rw [acts_standard]
  exact fun j => by rw [one_mul]; exact ha i a j

variable [IsDomain R] (D : Calculus (FractionRing R) ι)

theorem regular_local (hd : D.Regular R) (p : Ideal R) [p.IsPrime] : D.Regular (Localization.AtPrime p) := by
  let T := Localization.AtPrime p
  let F := FractionRing R
  intro i x
  obtain ⟨⟨a,s⟩,he⟩ := IsLocalization.surj p.primeCompl x
  have hh : algebraMap T F x * algebraMap R F s = algebraMap R F a := by
    rw [IsScalarTower.algebraMap_apply R T F s,← map_mul,he,← IsScalarTower.algebraMap_apply]
  have he' := congrArg (D.diff i) hh
  rw [D.product] at he'
  refine InRing.of_unit_mul (IsLocalization.map_units T s) ?_
  rw [← IsScalarTower.algebraMap_apply,eq_sub_of_add_eq he']
  exact ((hd i a).tower T).sub ((InRing.map x).mul ((hd i s).tower T))

variable (A : ι → Matrix (Fin r) (Fin r) (FractionRing R))

def Places (hd : D.Regular R) : Prop :=
  ∀ (p : Ideal R) [p.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime p)], p.height = 1 →
    (∀ i a b, InRing (Localization.AtPrime p) (A i a b)) ∨
    ∃ u : Localization.AtPrime p, IsLocalRing.maximalIdeal (Localization.AtPrime p) = Ideal.span {u} ∧
      (∀ i, D.base (D.regular_local hd p) i u ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p)) ∧
      ∃ N : Submodule (Localization.AtPrime p) (Row (FractionRing R) r),
        N.FG ∧ standards (FractionRing R) r ⊆ N ∧ ∀ i, MapsTo (D.row A i) N N

theorem local_lattices {hd : D.Regular R} (hp : D.Places A hd) :
    (D.rowOps A hd).LocalLattices (standards _ _) := by
  intro p _ _ he
  have hu := D.regular_local hd p
  refine ⟨D.rowOps A hu,rfl,?_⟩
  rcases hp p he with h | ⟨u,h₁,h₂,N,hn,hs,hc⟩
  · exact Or.inl (D.ordinary_stable A hu h)
  · exact Or.inr ⟨D.local_of_parameter A hu h₁ h₂,N,hn,hs,hc⟩

end Calculus

end SharpPeriods.Lattice

end

/-!
## A common denominator for the gauge

If c clears every original action matrix, derivatives of
order k are cleared by c to the power k. The double dual
therefore has the same fixed denominator of order r-1.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix

namespace SharpPeriods.Lattice

variable {R K ι : Type*} [CommRing R] [Field K] [Algebra R K] {r : ℕ}

theorem InRing.sum {α : Type*} (s : Finset α) {f : α → K} (h : ∀ i ∈ s, InRing R (f i)) :
    InRing R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (InRing.zero : InRing R (0 : K))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem cleared_succ {c : K} (hc : InRing R c) (k : ℕ) :
    cleared (r := r) R (c^k) ≤ cleared R (c^(k+1)) := by
  intro x hx i
  rw [pow_succ',mul_assoc]
  exact hc.mul (hx i)

namespace Calculus

variable (D : Calculus K ι) (A : ι → Matrix (Fin r) (Fin r) K)

theorem log_power (i : ι) (c : K) (n : ℕ) :
    c * D.diff i (c^n) = (n : K) * D.diff i c * c^n := by
  induction n with
  | zero => simp [D.one]
  | succ n ih =>
    rw [pow_succ,D.product,Nat.cast_succ]
    linear_combination c * ih

theorem diff_cleared (hD : D.Regular R) (i : ι) {c x : K} (hc : InRing R c) {n : ℕ} (hx : InRing R (c^n*x)) :
    InRing R (c^(n+1) * D.diff i x) := by
  have he : c^(n+1) * D.diff i x = c * D.diff i (c^n*x) - (n : K)*D.diff i c*(c^n*x) := by
    rw [pow_succ,D.product]
    linear_combination -x * D.log_power i c n
  have hn : InRing R (n : K) := ⟨n,map_natCast ..⟩
  rw [he]
  exact (hc.mul (D.regular_value hD i hx)).sub ((hn.mul (D.regular_value hD i hc)).mul hx)

def Cleared (c : K) : Prop := ∀ i a, A i a ∈ cleared R c

theorem row_cleared (hD : D.Regular R) {c : K} (hc : InRing R c) (hA : Cleared (R := R) A c)
    (i : ι) (n : ℕ) : MapsTo (D.row A i) (cleared (r := r) R (c^n)) (cleared (r := r) R (c^(n+1))) := by
  intro x hx k
  change InRing R (c^(n+1) * (D.diff i (x k) + ∑ j, x j * A i j k))
  rw [mul_add,Finset.mul_sum]
  refine (D.diff_cleared hD i hc (hx k)).add (InRing.sum _ fun j _ => ?_)
  rw [pow_succ,mul_mul_mul_comm]
  exact (hx j).mul (hA i j k)

theorem layer_denominator (hD : D.Regular R) {c : K} (hc : InRing R c) (hA : Cleared (R := R) A c)
    (t : ℕ) : (D.rowOps A hD).layer (standards K r) t ≤ cleared R (c^t) := by
  let F := D.rowOps A hD
  have hm : Monotone (fun k => cleared (r := r) R (c^k)) := monotone_nat_of_le_succ (cleared_succ hc)
  have hh (w : List ι) (x : Row K r) (hx : x ∈ standards K r) : F.word w x ∈ cleared R (c^w.length) := by
    induction w with
    | nil =>
      change x ∈ cleared R (c^0)
      rw [pow_zero,← span_standards]
      exact Submodule.subset_span hx
    | cons i w ih => exact D.row_cleared A hD hc hA i w.length ih
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,hx,w,hw,rfl⟩
  exact hm hw (hh w x hx)

variable [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (D : Calculus (FractionRing R) ι) (A : ι → Matrix (Fin r) (Fin r) (FractionRing R))

theorem rational_gauge (hD : D.Regular R) (hp : D.Places A hD) {c : R} (hc : c ≠ 0)
    (hA : Cleared (R := R) A (algebraMap R (FractionRing R) c)) :
    ∃ G : Gauge (D.rowOps A hD) (D.rowOps A hD).extended,
      ∀ i, G.rows i ∈ cleared R (algebraMap R (FractionRing R) (c^(r-1))) := by
  have hw := D.layer_denominator A hD (InRing.map c) hA (r-1)
  rw [← map_pow] at hw
  have hn : algebraMap R (FractionRing R) (c^(r-1)) ≠ 0 :=
    IsFractionRing.to_map_eq_zero_iff.not.mpr (pow_ne_zero _ hc)
  obtain ⟨⟨G⟩,hh⟩ := (D.rowOps A hD).gauge_cleared _ (D.dual A hD) (D.local_lattices A hp) hn hw
  exact ⟨G,fun i => hh (G.mem i)⟩

end Calculus

end SharpPeriods.Lattice