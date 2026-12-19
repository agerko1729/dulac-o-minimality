module

public import PeriodGauges.LocalSolve

@[expose] public section

/-!
# Polynomial presentations of lattices

Use a single denominator for all rows. Integral
pairings with such rows become equations in the
local ring after multiplication by its square.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix MvPolynomial SharpPeriods.Boxes SharpPeriods.Hermann SharpPeriods.Lattice

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a r k l : ℕ} {A : Affine n a} (D : A.Disc)

def fieldPoly := D.mapRing.comp D.pol

def liftRow (c : CPoly (n+a)) : (Fin r → D.Ring) →ₗ[D.Ring] Row D.Field r := load D.Ring (D.fieldPoly c)

def packed (c : CPoly (n+a)) (x : Fin r → CPoly (n+a)) := D.liftRow c (D.pol ∘ x)

theorem packed_apply (c : CPoly (n+a)) (x : Fin r → CPoly (n+a)) (i : Fin r) :
    D.packed c x i = D.fieldPoly (x i) / D.fieldPoly c := rfl

structure FrameGen (M : Submodule D.Ring (Row D.Field r)) (c : CPoly (n+a)) (k : ℕ) where
  count : ℕ
  small : count ≤ k
  row : Fin count → Fin r → CPoly (n+a)
  degree : ∀ i j, (row i j).totalDegree ≤ k
  generates : Submodule.span D.Ring (range (D.packed c ∘ row)) = M

variable {D} {M : Submodule D.Ring (Row D.Field r)} {c : CPoly (n+a)}

theorem FrameGen.mem (G : D.FrameGen M c k) (i) : D.packed c (G.row i) ∈ M :=
  by
    have h : D.packed c (G.row i) ∈ Submodule.span D.Ring (range (D.packed c ∘ G.row)) :=
      Submodule.subset_span ⟨i,rfl⟩
    rwa [G.generates] at h

theorem FrameGen.clears (G : D.FrameGen M c k) (hc : D.fieldPoly c ≠ 0) :
    M ≤ cleared D.Ring (D.fieldPoly c) := by
  rw [← G.generates,cleared_range hc]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨D.pol ∘ G.row i,rfl⟩

theorem packed_pair (x : Fin r → CPoly (n+a)) (y : Fin r → D.Ring) :
    D.packed c x ⬝ᵥ D.liftRow c y = D.mapRing (pair (D.pol ∘ x) y) / D.fieldPoly c ^ 2 := by
  change (∑ j, (D.fieldPoly (x j) / D.fieldPoly c) * (D.mapRing (y j) / D.fieldPoly c)) = _
  simp only [div_mul_div_comm,← Finset.sum_div,← pow_two,pair,map_sum,map_mul]
  rfl

namespace FrameGen

variable (G : D.FrameGen M c k)

def test (i : Fin G.count) : Fin r ⊕ Fin G.count → CPoly (n+a) :=
  Sum.elim (G.row i) (fun j => if i = j then -c^2 else 0)

theorem pair_test (x : Fin r ⊕ Fin G.count → D.Ring) (i : Fin G.count) :
    pair (D.eqMap G.test i) x =
      pair (D.pol ∘ G.row i) (x ∘ Sum.inl) - D.pol c ^ 2 * x (.inr i) := by
  simp [pair,Fintype.sum_sum_type,eqMap,test,apply_ite,ite_mul,sub_eq_add_neg]

theorem dual_eq : dualRows D.Ring (M : Set (Row D.Field r)) =
    dualRows D.Ring (range (D.packed c ∘ G.row)) := by
  rw [← dual_span (range (D.packed c ∘ G.row)),G.generates]

theorem test_solution (hc : D.fieldPoly c ≠ 0) (x : Fin r ⊕ Fin G.count → D.Ring)
    (hx : Solution (D.eqMap G.test) x) :
    D.liftRow c (x ∘ Sum.inl) ∈ dualRows D.Ring (M : Set (Row D.Field r)) := by
  rw [G.dual_eq]
  rintro _ ⟨i,rfl⟩
  have he := hx i
  rw [pair_test,sub_eq_zero] at he
  refine ⟨x (.inr i),?_⟩
  rw [Function.comp_apply,packed_pair,he,map_mul,map_pow]
  exact (mul_div_cancel_left₀ _ (pow_ne_zero 2 hc)).symm

theorem test_exists (hc : D.fieldPoly c ≠ 0) (x : Fin r → D.Ring)
    (hx : D.liftRow c x ∈ dualRows D.Ring (M : Set (Row D.Field r))) :
    ∃ y, Solution (D.eqMap G.test) (Sum.elim x y) := by
  choose y hy using fun i => hx _ (G.mem i)
  refine ⟨y,fun i => ?_⟩
  rw [pair_test,sub_eq_zero]
  apply IsFractionRing.injective D.Ring D.Field
  change D.mapRing (pair (D.pol ∘ G.row i) x) = D.mapRing (D.pol c ^ 2 * y i)
  rw [map_mul,map_pow]
  have h := hy i
  rw [packed_pair] at h
  exact ((eq_div_iff (pow_ne_zero 2 hc)).mp h).symm.trans (mul_comm ..)

end FrameGen

end SharpPeriods.AlgebraicChart.Affine.Disc

end

/-!
## A bounded presentation of the reflexive hull

Take a local kernel twice. The first system presents
the dual lattice, and the second presents the hull.
Both presentations can use the original denominator.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix MvPolynomial SharpPeriods.Boxes SharpPeriods.Hermann SharpPeriods.Lattice

namespace SharpPeriods.Hermann

def dualRate (k : ℕ) := localRate (2*k)

def hullRate (k : ℕ) := dualRate (dualRate k)

theorem dual_pr : Primrec dualRate := localRate_pr.comp (prMul (.const 2) .id)

theorem hull_pr : Primrec hullRate := dual_pr.comp dual_pr

theorem dual_large (k : ℕ) : k ≤ dualRate k := (show k ≤ 2*k by omega).trans (local_large _)

theorem hull_large (k : ℕ) : k ≤ hullRate k := (dual_large k).trans (dual_large _)

end SharpPeriods.Hermann

namespace SharpPeriods.AlgebraicChart.Affine.Disc.FrameGen

variable {n a r k : ℕ} {A : Affine n a} {D : A.Disc} {M : Submodule D.Ring (Row D.Field r)}
    {c : CPoly (n+a)} (G : D.FrameGen M c k)

include G

set_option maxHeartbeats 800000 in
theorem dual (hc : D.fieldPoly c ≠ 0) (hn : n+a ≤ k) (ha : ∀ i, (A.eqs i).totalDegree ≤ k)
    (hr : r ≤ k) (hd : c.totalDegree ≤ k)
    (hh : dualRows D.Ring (M : Set (Row D.Field r)) ≤ cleared D.Ring (D.fieldPoly c)) :
    Nonempty (D.FrameGen (dualRows D.Ring (M : Set (Row D.Field r))) c (dualRate k)) := by
  have hk : k ≤ 2*k := by omega
  have hG := G.small
  have hM (i j) : (G.test i j).totalDegree ≤ 2*k := by
    rcases j with j | j
    · exact (G.degree i j).trans hk
    · simp only [test,Sum.elim_inr]
      split
      · rw [← zero_sub]
        exact (degree_sub ..).trans (max_le (by simp) ((totalDegree_pow ..).trans (by omega)))
      · simp
  obtain ⟨H⟩ := D.localGen G.test (hn.trans hk) (fun i => (ha i).trans hk)
    (by simpa using hG.trans hk) (by simp only [Fintype.card_sum,Fintype.card_fin]; omega) hM
  let F := fun p j => H.poly p (.inl j)
  refine ⟨⟨H.count,H.small,F,fun p j => H.degree p _,le_antisymm ?_ ?_⟩⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change D.liftRow c ((D.eqMap H.poly i) ∘ Sum.inl) ∈ dualRows D.Ring (M : Set (Row D.Field r))
    exact G.test_solution hc (D.eqMap H.poly i) (H.solves i)
  · intro u hu
    rw [cleared_range hc] at hh
    obtain ⟨x,rfl⟩ := hh hu
    obtain ⟨y,hy⟩ := G.test_exists hc x hu
    obtain ⟨s,hs⟩ := H.generate _ hy
    have he : ∑ p, s p • (D.pol ∘ F p) = x := by
      funext j
      simpa only [Hermann.mix,eqMap,F,Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        Sum.elim_inl] using congrFun hs (.inl j)
    apply (Submodule.mem_span_range_iff_exists_fun _).mpr
    refine ⟨s,?_⟩
    change (∑ p, s p • D.liftRow c (D.pol ∘ F p)) = D.liftRow c x
    rw [← he,map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul ..).symm

theorem double (hc : D.fieldPoly c ≠ 0) (hn : n+a ≤ k) (ha : ∀ i, (A.eqs i).totalDegree ≤ k)
    (hr : r ≤ k) (hd : c.totalDegree ≤ k) (hs : standards D.Field r ⊆ M) :
    Nonempty (D.FrameGen (hull D.Ring (M : Set (Row D.Field r))) c (hullRate k)) := by
  have ht : dualRows D.Ring (M : Set (Row D.Field r)) ≤ cleared D.Ring (D.fieldPoly c) := by
    intro x hx i
    have hi := dual_integral hs hx i
    rw [one_mul] at hi
    exact (InRing.map (D.pol c)).mul hi
  obtain ⟨L⟩ := G.dual hc hn ha hr hd ht
  have hk := dual_large k
  exact L.dual hc (hn.trans hk) (fun i => (ha i).trans hk) (hr.trans hk) (hd.trans hk)
    (hull_cleared (G.clears hc))

end SharpPeriods.AlgebraicChart.Affine.Disc.FrameGen

end

/-!
## Exact numerators of logarithmic derivatives

For a quotient with denominator `d`, the Jacobian
determinant times `d^2` clears every direction.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix MvPolynomial SharpPeriods.Boxes SharpPeriods.Hermann SharpPeriods.Lattice

namespace SharpPeriods.AlgebraicChart.Affine

variable {n a : ℕ} (A : Affine n a)

def logNum (i : Fin n) (p : CPoly (n+a)) := A.eqs (i.castAdd a) * A.jacNum (i.castAdd a) p

def ratNum (i : Fin n) (p d : CPoly (n+a)) := A.logNum i p*d - p*A.logNum i d

namespace Disc

variable {A} (D : A.Disc)

theorem jacDen_ne : D.fieldPoly A.jacDen ≠ 0 := (D.jacDen_unit.map D.mapRing).ne_zero

theorem log_rule (i : Fin n) (p : CPoly (n+a)) :
    D.calculus.diff i (D.fieldPoly p) = D.fieldPoly (A.logNum i p) / D.fieldPoly A.jacDen := by
  have he : D.δ i (D.pol p) = D.marked i * (D.paramsDiff i).op (D.pol p) := by
    rw [D.derive,mul_assoc]
    rfl
  apply (eq_div_iff D.jacDen_ne).mpr
  have h : D.δ i (D.pol p) * D.pol A.jacDen = D.pol (A.logNum i p) := by
    rw [he,mul_assoc,mul_comm _ (D.pol A.jacDen),D.paramsDiff_jac,logNum,map_mul]
    rfl
  have ht := (D.calculus.base_eq D.regular_ring i (D.pol p)).symm
  change D.calculus.diff i (D.fieldPoly p) = D.mapRing (D.δ i (D.pol p)) at ht
  rw [ht]
  exact ((map_mul D.mapRing _ _).symm.trans (congrArg D.mapRing h))

theorem rat_rule (i : Fin n) (p d : CPoly (n+a)) (hd : D.fieldPoly d ≠ 0) :
    D.calculus.diff i (D.fieldPoly p / D.fieldPoly d) =
      D.fieldPoly (A.ratNum i p d) / (D.fieldPoly A.jacDen * D.fieldPoly d ^ 2) := by
  rw [D.calculus.quotient i _ _ hd,D.log_rule,D.log_rule,ratNum,map_sub,map_mul,map_mul]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

end Disc

end SharpPeriods.AlgebraicChart.Affine

end

/-!
## Degree bounds for the Jacobian and the derivative numerators
-/

noncomputable section

set_option autoImplicit false

open Set Matrix MvPolynomial SharpPeriods.Boxes SharpPeriods.Hermann

namespace SharpPeriods.Hermann

variable {n m k : ℕ} {M : Matrix (Fin m) (Fin m) (CPoly n)}

theorem degree_det (h : ∀ i j, (M i j).totalDegree ≤ k) : M.det.totalDegree ≤ m*k := by
  simpa only [Fintype.card_fin] using degree_det_card h

theorem degree_adj (h : ∀ i j, (M i j).totalDegree ≤ k) (i j) :
    (M.adjugate i j).totalDegree ≤ m*k := by
  simpa only [Fintype.card_fin] using degree_adj_card h i j

end SharpPeriods.Hermann

namespace SharpPeriods.AlgebraicChart.Affine

variable {n a k : ℕ} (A : Affine n a) (hn : n+a ≤ k) (ha : ∀ i, (A.eqs i).totalDegree ≤ k)

include ha in
theorem degree_jac (i j) : (jacobian A.eqs i j).totalDegree ≤ k := (degree_partial ..).trans (ha i)

include hn ha in
theorem degree_jacDen : A.jacDen.totalDegree ≤ k*k :=
  (degree_det (A.degree_jac ha)).trans (Nat.mul_le_mul_right k hn)

include hn ha in
theorem degree_logNum (i : Fin n) (p : CPoly (n+a)) :
    (A.logNum i p).totalDegree ≤ k + (p.totalDegree+k*k) := by
  apply (totalDegree_mul ..).trans
  refine Nat.add_le_add (ha _) (totalDegree_finsetSum_le fun j _ => ?_)
  exact (totalDegree_mul ..).trans (Nat.add_le_add (degree_partial _ _)
    ((degree_adj (A.degree_jac ha) _ _).trans (Nat.mul_le_mul_right k hn)))

include hn ha in
theorem degree_ratNum (i : Fin n) (p d : CPoly (n+a)) :
    (A.ratNum i p d).totalDegree ≤ k+k*k+p.totalDegree+d.totalDegree := by
  have hp := A.degree_logNum hn ha i p
  have hd := A.degree_logNum hn ha i d
  exact (degree_sub ..).trans (max_le ((totalDegree_mul ..).trans (by omega))
    ((totalDegree_mul ..).trans (by omega)))

end SharpPeriods.AlgebraicChart.Affine