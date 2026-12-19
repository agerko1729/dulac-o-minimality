module

public import PeriodAlteration.Sweep
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-!
# Polynomial equations and a scaled projection onto their kernel

A maximal minor yields a projection after clearing
the denominator. Its degree grows linearly in the
number of unknowns.
-/

noncomputable section

set_option autoImplicit false

open MvPolynomial SharpPeriods.Boxes

namespace SharpPeriods.Hermann

variable {ι κ τ : Type} [Fintype κ] {R : Type} [CommRing R]

def pair (x y : κ → R) := ∑ j, x j * y j

def Solution (M : ι → κ → R) (x : κ → R) : Prop := ∀ i, pair (M i) x = 0

def mix [Fintype τ] (F : τ → κ → R) (c : τ → R) (i : κ) := ∑ j, c j * F j i

theorem pair_sub (x y z : κ → R) : pair x (y-z) = pair x y - pair x z := by
  simp [pair,mul_sub,Finset.sum_sub_distrib]

theorem pair_scale (x y : κ → R) (c : R) : pair x (c • y) = c * pair x y := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem pair_mix [Fintype τ] (x : κ → R) (F : τ → κ → R) (c : τ → R) :
    pair x (mix F c) = ∑ j, c j * pair x (F j) := by
  simp only [pair,mix,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

variable {M : ι → κ → R} {x y : κ → R}

theorem Solution.sub (h : Solution M x) (k : Solution M y) : Solution M (x-y) := by
  intro i
  rw [pair_sub,h i,k i,sub_self]

theorem Solution.mix [Fintype τ] {F : τ → κ → R} (h : ∀ j, Solution M (F j)) (c : τ → R) :
    Solution M (Hermann.mix F c) := by
  intro i
  rw [pair_mix]
  exact Finset.sum_eq_zero fun j _ => by rw [h j i,mul_zero]

theorem Solution.map {S : Type} [CommRing S] (h : Solution M x) (f : R →+* S) :
    Solution (fun i j => f (M i j)) (fun j => f (x j)) := by
  intro i
  simpa only [pair,map_sum,map_mul,map_zero] using congrArg f (h i)

variable {n d : ℕ}

theorem degree_sub (x y : CPoly n) : (x-y).totalDegree ≤ max x.totalDegree y.totalDegree := by
  rw [sub_eq_add_neg]
  have h : -y = C (-1:ℂ)*y := by simp
  rw [h]
  refine (totalDegree_add ..).trans (max_le (le_max_left ..) ?_)
  exact (totalDegree_mul ..).trans (by simp)

structure Projector (M : ι → κ → CPoly n) (t : Finset ι) (k : ℕ) where
  den : CPoly n
  col : κ → κ → CPoly n
  ne : den ≠ 0
  small : den.totalDegree ≤ k
  degree : ∀ i j, (col i j).totalDegree ≤ k
  solves : ∀ i ∈ t, ∀ j, pair (M i) (col j) = 0
  acts : ∀ x, Solution M x → mix col x = den • x

end SharpPeriods.Hermann

end

/-!
## Bounded families of solutions
-/

noncomputable section

set_option autoImplicit false

open MvPolynomial SharpPeriods.Boxes

namespace SharpPeriods.Hermann

variable {ι κ τ : Type} [Fintype κ] {n d k : ℕ}

structure KernelGen (M : ι → κ → CPoly n) (k : ℕ) where
  count : ℕ
  small : count ≤ k
  rows : Fin count → κ → CPoly n
  degree : ∀ p j, (rows p j).totalDegree ≤ k
  solves : ∀ p, Solution M (rows p)
  generate : ∀ x, Solution M x → ∃ c, mix rows c = x

variable {M : ι → κ → CPoly n}

theorem KernelGen.of_family [Fintype τ] (F : τ → κ → CPoly n) (hc : Fintype.card τ ≤ k)
    (hd : ∀ p j, (F p j).totalDegree ≤ k) (hs : ∀ p, Solution M (F p))
    (hg : ∀ x, Solution M x → ∃ c, mix F c = x) : Nonempty (KernelGen M k) := by
  let e := (Fintype.equivFin τ).symm
  refine ⟨⟨_,hc,F ∘ e,fun p => hd _,fun p => hs _,?_⟩⟩
  intro x hx
  obtain ⟨c,rfl⟩ := hg x hx
  exact ⟨c ∘ e,funext fun j => e.sum_comp (fun p => c p * F p j)⟩

variable [Fintype ι]

theorem Projector.solution (P : Projector M Finset.univ d) (j : κ) : Solution M (P.col j) :=
  fun i => P.solves i (Finset.mem_univ _) j

theorem Projector.of_unit (P : Projector M Finset.univ d) (hc : Fintype.card κ ≤ k)
    (hd : d ≤ k) (hu : IsUnit P.den) : Nonempty (KernelGen M k) := by
  apply KernelGen.of_family P.col hc (fun i j => (P.degree i j).trans hd) P.solution
  obtain ⟨u,hu⟩ := hu
  intro x hx
  refine ⟨fun j => (↑(u⁻¹) : CPoly n) * x j,?_⟩
  funext j
  simp only [mix,mul_assoc,← Finset.mul_sum]
  change (↑(u⁻¹) : CPoly n) * mix P.col x j = x j
  rw [P.acts x hx,Pi.smul_apply,smul_eq_mul,← hu,← mul_assoc,Units.inv_mul,one_mul]

end SharpPeriods.Hermann

end

/-!
## Degrees under substitution and differentiation
-/

noncomputable section

set_option autoImplicit false

open MvPolynomial SharpPeriods.Boxes

namespace SharpPeriods.Hermann

variable {n m d : ℕ}

theorem degree_partial (i : Fin n) (p : CPoly n) : (pderiv i p).totalDegree ≤ p.totalDegree := by
  apply Finset.sup_le
  intro s hs
  have hc := mem_support_iff.mp hs
  rw [coeff_pderiv] at hc
  have ht := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hc))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at ht
  exact (Nat.le_add_right ..).trans ht

theorem degree_powers (q : Fin n → CPoly m) (hq : ∀ i, (q i).totalDegree ≤ d) (s : Fin n →₀ ℕ) :
    (∏ i ∈ s.support, q i ^ s i).totalDegree ≤ (s.sum fun _ t => t)*d := by
  refine (totalDegree_finsetProd ..).trans ?_
  rw [Finsupp.sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hq i))

theorem degree_compose (q : Fin n → CPoly m) (hq : ∀ i, (q i).totalDegree ≤ d) (p : CPoly n) :
    (p.eval₂ C q).totalDegree ≤ p.totalDegree*d := by
  change ((eval₂Hom C q) p).totalDegree ≤ _
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  change ((monomial s (p.coeff s)).eval₂ C q).totalDegree ≤ _
  rw [eval₂_monomial,Finsupp.prod]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  exact (degree_powers q hq s).trans (Nat.mul_le_mul_right _ (le_totalDegree hs))

end SharpPeriods.Hermann

end

/-!
## A minor with the maximal number of equation rows

Complete the rows with standard vectors. Replacing
any unused standard row by any equation must make
the determinant vanish. The corresponding column
of the adjugate therefore solves all equations.
-/

noncomputable section

set_option autoImplicit false

open MvPolynomial Matrix SharpPeriods.Boxes

namespace SharpPeriods.Hermann

section Minors

variable {α : Type} [Fintype α] [DecidableEq α] {n k : ℕ} {M : Matrix α α (CPoly n)}

theorem degree_det_card (h : ∀ i j, (M i j).totalDegree ≤ k) : M.det.totalDegree ≤ Fintype.card α*k := by
  rw [det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  have hh : (∏ i, M (σ i) i).totalDegree ≤ Fintype.card α*k := by
    apply (totalDegree_finsetProd ..).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using hh
  · have he := (degree_sub 0 (∏ i, M (σ i) i)).trans (max_le (by simp) hh)
    simpa [hs] using he

theorem degree_adj_card (h : ∀ i j, (M i j).totalDegree ≤ k) (i j) :
    (M.adjugate i j).totalDegree ≤ Fintype.card α*k := by
  rw [adjugate_apply]
  apply degree_det_card
  intro s t
  by_cases hs : s = j
  · subst s
    rw [updateRow_self,Pi.single_apply]
    split <;> simp
  · rw [updateRow_ne hs]
    exact h _ _

end Minors

namespace Completion

variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {n k : ℕ} (M : ι → κ → CPoly n)

def square (u : κ → Option ι) : Matrix κ κ (CPoly n) := fun j => (u j).elim (Pi.single j 1) M

def used (u : κ → Option ι) := Finset.univ.filter fun j => (u j).isSome

omit [Fintype κ] in
theorem initial : square M (fun _ => none) = 1 := by
  ext i j
  simp [square,one_apply,Pi.single_apply,eq_comm]

omit [Fintype κ] in
theorem update (u : κ → Option ι) (i : ι) (j : κ) :
    square M (Function.update u j (some i)) = (square M u).updateRow j (M i) := by
  funext a
  by_cases ha : a = j
  · subst a; simp [square]
  · simp [square,ha]

theorem increase (u : κ → Option ι) (i : ι) (j : κ) (h : u j = none) :
    (used u).card < (used (Function.update u j (some i))).card := by
  have he : used (Function.update u j (some i)) = insert j (used u) := by
    ext a
    by_cases ha : a = j <;> simp [used,ha]
  rw [he,Finset.card_insert_of_notMem (by simp [used,h])]
  omega

theorem select [Fintype ι] : ∃ u : κ → Option ι,
    (square M u).det ≠ 0 ∧ ∀ i j, u j = none → ((square M u).updateRow j (M i)).det = 0 := by
  classical
  let S := Finset.univ.filter (fun u : κ → Option ι => (square M u).det ≠ 0)
  have hs : S.Nonempty := ⟨fun _ => none,by simp [S,initial]⟩
  obtain ⟨u,hu,he⟩ := Finset.exists_max_image S (fun u => (used u).card) hs
  refine ⟨u,(Finset.mem_filter.mp hu).2,fun i j hj => ?_⟩
  by_contra hn
  apply (increase u i j hj).not_ge
  apply he
  simpa [S,update] using hn

omit [Fintype κ] in
theorem degree (hm : ∀ i j, (M i j).totalDegree ≤ k) (u : κ → Option ι) (i j) :
    (square M u i j).totalDegree ≤ k := by
  unfold square
  cases u i with
  | none => simp only [Option.elim_none,Pi.single_apply]; split <;> simp
  | some _ => exact hm _ _

end Completion

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n k : ℕ} (M : ι → κ → CPoly n)

theorem minorProject (h : ∀ i j, (M i j).totalDegree ≤ k) :
    Nonempty (Projector M Finset.univ (Fintype.card κ*k)) := by
  classical
  obtain ⟨u,hu,hr⟩ := Completion.select M
  let A := Completion.square M u
  have he (i j) : (A i j).totalDegree ≤ k := Completion.degree M h u i j
  let L := fun j => if u j = none then A.adjugate.col j else 0
  refine ⟨⟨A.det,L,hu,degree_det_card he,?_,?_,?_⟩⟩
  · intro i j
    unfold L
    split
    · exact degree_adj_card he j i
    · simp
  · intro i _ j
    by_cases hj : u j = none
    · rw [show L j = A.adjugate.col j by simp [L,hj]]
      have hn := hr i j hj
      rw [← cramer_transpose_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose,mulVec_transpose] at hn
      exact hn
    · simp [L,hj,pair]
  · intro x hx
    have hp : mix L x = A.adjugate *ᵥ A *ᵥ x := by
      funext j
      apply Finset.sum_congr rfl
      intro t _
      change x t * L t j = A.adjugate j t * (A t ⬝ᵥ x)
      cases ht : u t with
      | none =>
        rw [show A t = Pi.single t 1 by simp [A,Completion.square,ht],single_dotProduct,one_mul]
        simp [L,ht,mul_comm]
      | some i =>
        rw [show A t = M i by simp [A,Completion.square,ht],show M i ⬝ᵥ x = 0 from hx i]
        simp [L,ht]
    rw [hp,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]

end SharpPeriods.Hermann