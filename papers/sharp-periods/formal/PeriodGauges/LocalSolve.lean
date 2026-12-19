module

public import PeriodGauges.AuxiliaryIdeal
public import PeriodGauges.Hermann

@[expose] public section

/-!
# Clearing finitely many local equations

The denominators used to lift a given relation need no
degree bound. The generating set will come from the
original polynomial system augmented by auxiliary equations.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Hermann
open SharpPeriods.HolomorphicGerm

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a : ℕ} {A : Affine n a} (D : A.Disc) {ι : Type} [Fintype ι]

theorem unit_pol {p : CPoly (n+a)} : IsUnit (D.pol p) ↔ eval D.center p ≠ 0 := by
  rw [local_unit,D.pol_value]

theorem clear_family (x : ι → D.Ring) : ∃ (q : CPoly (n+a)) (p : ι → CPoly (n+a)),
    eval D.center q ≠ 0 ∧ ∀ i, D.pol q * x i = D.pol (p i) := by
  classical
  choose p q hq he using fun i => (x i).property
  let b := ∏ i, q i
  refine ⟨b,fun i => (∏ j ∈ Finset.univ.erase i, q j)*p i,?_,?_⟩
  · rw [show b = ∏ i, q i from rfl,map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [← D.lift_zero]
    exact (den_iff _).mp (hq i)
  · intro i
    have hi : D.pol (p i) = D.pol (q i) * x i := Subtype.ext (he i)
    rw [map_mul,hi,← mul_assoc,← map_mul,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem clear_kernel (f : ι → CPoly (n+a)) (h : ∀ i, D.pol (f i) = 0) :
    ∃ (q : CPoly (n+a)) (p : ι → Fin a → CPoly (n+a)), eval D.center q ≠ 0 ∧
      ∀ i, q * f i = ∑ t, p i t * A.eqs (t.natAdd n) := by
  let E := D.ambient
  choose g hg using fun i => Ideal.mem_span_range_iff_exists_fun.mp (D.auxiliary_member (h i))
  obtain ⟨q,p,hq,hp⟩ := E.clear_family (fun b : ι × Fin a => g b.1 b.2)
  refine ⟨q,fun i t => p (i,t),D.ambient_center ▸ hq,?_⟩
  intro i
  apply D.ambient_injective
  rw [map_mul,map_sum,← hg i,Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [map_mul,← mul_assoc,hp (i,t)]

end SharpPeriods.AlgebraicChart.Affine.Disc

end

/-!
## Lifting local relations to polynomial syzygies

An auxiliary column for each equation and each defining
polynomial records its multiple in the ambient ideal.
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Hermann
open SharpPeriods.HolomorphicGerm

namespace SharpPeriods.AlgebraicChart.Affine

variable {n a : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (A : Affine n a)
    (M : ι → κ → CPoly (n+a))

def augment (i : ι) : κ ⊕ (ι × Fin a) → CPoly (n+a) := by
  classical
  exact Sum.elim (M i) (fun t => if i = t.1 then A.eqs (t.2.natAdd n) else 0)

theorem pair_augment (x : κ ⊕ (ι × Fin a) → CPoly (n+a)) (i : ι) :
    pair (A.augment M i) x =
      pair (M i) (x ∘ Sum.inl) + ∑ t : Fin a, A.eqs (t.natAdd n) * x (.inr (i,t)) := by
  classical
  simp only [pair,Fintype.sum_sum_type,Fintype.sum_prod_type,augment,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

namespace Disc

variable {A} (D : A.Disc) (M : ι → κ → CPoly (n+a))

def eqMap (i : ι) (j : κ) := D.pol (M i j)

theorem augment_solution {x} (hx : Solution (A.augment M) x) :
    Solution (D.eqMap M) (fun j => D.pol (x (.inl j))) := by
  intro i
  have h := congrArg D.pol (hx i)
  rw [pair_augment] at h
  simpa only [pair,map_add,map_sum,map_mul,D.auxiliary_zero,zero_mul,Finset.sum_const_zero,add_zero,
    Function.comp_apply,map_zero,eqMap] using h

theorem augment_lift {x} (hx : Solution (D.eqMap M) x) :
    ∃ (u : D.Ring) (y : κ ⊕ (ι × Fin a) → CPoly (n+a)),
    IsUnit u ∧ Solution (A.augment M) y ∧ ∀ i, D.pol (y (.inl i)) = u * x i := by
  obtain ⟨q,p,hq,hp⟩ := D.clear_family x
  have hh (i) : D.pol (pair (M i) p) = 0 := by
    change D.pol (∑ j, M i j * p j) = 0
    simp only [map_sum,map_mul,← hp,mul_left_comm _ (D.pol q),← Finset.mul_sum]
    change D.pol q * pair (D.eqMap M i) x = 0
    rw [hx i,mul_zero]
  obtain ⟨t,z,ht,hz⟩ := D.clear_kernel _ hh
  let y := Sum.elim (t • p) (fun i : ι × Fin a => -z i.1 i.2)
  refine ⟨D.pol t * D.pol q,y,(D.unit_pol.mpr ht).mul (D.unit_pol.mpr hq),?_,?_⟩
  · intro i
    rw [pair_augment]
    change pair (M i) (t • p) + ∑ j : Fin a, A.eqs (j.natAdd n) * -z i j = 0
    rw [pair_scale,hz,← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun _ _ => by ring
  · intro i
    change D.pol (t * p i) = _
    rw [map_mul,← hp,mul_assoc]

end Disc

end SharpPeriods.AlgebraicChart.Affine

end

/-!
## Degree bounds for relations in a smooth local ring

The generators themselves have polynomial representatives.
A prescribed solution is their linear combination with
coefficients in the local ring of the chart.
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpPeriods.Boxes SharpPeriods.Hermann

namespace SharpPeriods.Hermann

def localRate (k : ℕ) := rate k (k+k*k)

theorem localRate_pr : Primrec localRate := rate_pr.comp .id (prAdd .id (prMul .id .id))

theorem rate_mono_n (k : ℕ) : Monotone (fun n => rate n k) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold rate
  apply Nat.mul_le_mul
  · rw [pow_succ]; omega
  · rw [Function.iterate_succ_apply' step (n+1)]
    exact step_large _

theorem local_large (k : ℕ) : k ≤ localRate k := (Nat.le_add_right ..).trans (rate_large ..)

end SharpPeriods.Hermann

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {A : Affine n a}
    (D : A.Disc) (M : ι → κ → CPoly (n+a))

structure LocalGen (k : ℕ) where
  count : ℕ
  small : count ≤ k
  poly : Fin count → κ → CPoly (n+a)
  degree : ∀ i j, (poly i j).totalDegree ≤ k
  solves : ∀ i, Solution (D.eqMap M) (D.eqMap poly i)
  generate : ∀ x, Solution (D.eqMap M) x → ∃ c, mix (D.eqMap poly) c = x

theorem localGen (hn : n+a ≤ k) (ha : ∀ i, (A.eqs i).totalDegree ≤ k)
    (hi : Fintype.card ι ≤ k) (hj : Fintype.card κ ≤ k) (hm : ∀ i j, (M i j).totalDegree ≤ k) :
    Nonempty (D.LocalGen M (localRate k)) := by
  let b := k+k*k
  have hk : k ≤ b := Nat.le_add_right ..
  have hl : rate (n+a) b ≤ localRate k := rate_mono_n _ hn
  have ht : Fintype.card (κ ⊕ (ι × Fin a)) ≤ b := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact Nat.add_le_add hj (Nat.mul_le_mul hi (by omega))
  have hs i j : (A.augment M i j).totalDegree ≤ b := by
    rcases j with j | ⟨x,t⟩
    · exact (hm i j).trans hk
    · simp only [augment,Sum.elim_inr]
      split
      · exact (ha _).trans hk
      · simp
  obtain ⟨G⟩ := kernel _ b (A.augment M) (hi.trans hk) ht hs
  let F := fun p j => G.rows p (.inl j)
  refine ⟨⟨G.count,G.small.trans hl,F,fun i j => (G.degree i _).trans hl,
    fun i => D.augment_solution M (G.solves i),?_⟩⟩
  intro x hx
  obtain ⟨u,y,hu,hy,he⟩ := D.augment_lift M hx
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨c,hc⟩ := G.generate y hy
  refine ⟨fun p => v * D.pol (c p),?_⟩
  funext j
  simp only [mix,eqMap,F,mul_assoc,← Finset.mul_sum,← map_mul,← map_sum]
  change v * D.pol (mix G.rows c (.inl j)) = _
  rw [hc,he,← mul_assoc,mul_comm v,hv,one_mul]

end SharpPeriods.AlgebraicChart.Affine.Disc

end

/-!
## Bounded solutions of inhomogeneous local equations

A local solution gives a homogeneous solution with a unit
final coordinate. Some polynomial generator then already
has a unit final coordinate. Divide by this common
denominator to obtain the bounded local solution.
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpPeriods.Boxes SharpPeriods.Hermann SharpPeriods.HolomorphicGerm

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {A : Affine n a}
    (D : A.Disc) (M : ι → κ → CPoly (n+a)) (b : ι → CPoly (n+a))

def withRhs (i : ι) : κ ⊕ Unit → CPoly (n+a) := Sum.elim (M i) (fun _ => -b i)

omit [Fintype ι] in
theorem pair_rhs (v : κ ⊕ Unit → D.Ring) (i : ι) :
    pair (D.eqMap (withRhs M b) i) v = pair (D.eqMap M i) (v ∘ Sum.inl) - D.pol (b i) * v (.inr ()) := by
  simp [pair,eqMap,withRhs,Fintype.sum_sum_type,sub_eq_add_neg]

theorem bounded_solution (hn : n+a ≤ k) (ha : ∀ i, (A.eqs i).totalDegree ≤ k)
    (hi : Fintype.card ι ≤ k) (hj : Fintype.card κ+1 ≤ k) (hm : ∀ i j, (M i j).totalDegree ≤ k)
    (hb : ∀ i, (b i).totalDegree ≤ k) (x : κ → D.Ring) (hx : ∀ i, pair (D.eqMap M i) x = D.pol (b i)) :
    ∃ (q : CPoly (n+a)) (p : κ → CPoly (n+a)), q.totalDegree ≤ localRate k ∧
      (∀ j, (p j).totalDegree ≤ localRate k) ∧ eval D.center q ≠ 0 ∧
      ∀ i, pair (D.eqMap M i) (D.pol ∘ p) = D.pol (b i) * D.pol q := by
  have hM (i j) : (withRhs M b i j).totalDegree ≤ k := by
    rcases j with j | _
    · exact hm i j
    change (-b i).totalDegree ≤ k
    rw [← zero_sub]
    exact (degree_sub ..).trans (max_le (by simp) (hb i))
  obtain ⟨G⟩ := D.localGen (withRhs M b) hn ha hi (by simpa using hj) hM
  let v : κ ⊕ Unit → D.Ring := Sum.elim x (fun _ => 1)
  have hv : Solution (D.eqMap (withRhs M b)) v := by
    intro i
    rw [pair_rhs]
    exact sub_eq_zero.mpr ((hx i).trans (mul_one _).symm)
  obtain ⟨c,hc⟩ := G.generate v hv
  have ht : ∃ t, eval D.center (G.poly t (.inr ())) ≠ 0 := by
    by_contra! he
    have hu := congrArg (value D.germ_analytic) (congrFun hc (.inr ()))
    simp only [mix,eqMap,map_sum,map_mul,pol_value,he,mul_zero,Finset.sum_const_zero,v,Sum.elim_inr,map_one] at hu
    exact zero_ne_one hu
  obtain ⟨t,ht⟩ := ht
  refine ⟨G.poly t (.inr ()),G.poly t ∘ Sum.inl,G.degree t _,fun i => G.degree t _,ht,?_⟩
  intro i
  have h := G.solves t i
  rw [pair_rhs] at h
  exact sub_eq_zero.mp h

end SharpPeriods.AlgebraicChart.Affine.Disc