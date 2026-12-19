module

public import PeriodAlteration.Atlas
public import PeriodAlteration.Bounds

@[expose] public section

/-!
# Projective charts with bounded orders
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The projective pullback has the original degree bound
-/

section Homogenize

namespace Projective

open MvPolynomial

variable {n : ℕ} (i : Option (Fin n))

def place (j : Fin n) : Boxes.CPoly n := if i = some j then 1 else X j

theorem place_deg (j : Fin n) : (place i j).totalDegree ≤ 1 := by
  unfold place; split <;> simp

theorem divisor_deg : (divisor i).totalDegree ≤ 1 := by cases i <;> simp [divisor]

theorem place_eval (j : Fin n) (x : Space n) (h : den i x ≠ 0) :
    eval x (place i j) = den i x * change i x j := by
  by_cases he : i = some j
  · subst i; simp [change,h,place,num]
  simp [change,h,place,num,he]

def homogeneous (i : Option (Fin n)) (P : Boxes.CPoly n) : Boxes.CPoly n :=
  ∑ a ∈ P.support, C (P.coeff a) * (∏ j ∈ a.support, place i j ^ a j) *
    divisor i ^ (P.totalDegree-Sweep.weight a)

theorem homogeneous_deg (P : Boxes.CPoly n) : (homogeneous i P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_finsetSum_le fun a ha => ?_
  have he : (∏ j ∈ a.support, place i j ^ a j).totalDegree ≤ Sweep.weight a := by
    refine (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun j _ => ?_)
    exact (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left (a j) (place_deg i j))
  have h₁ : (C (P.coeff a) * (∏ j ∈ a.support, place i j ^ a j)).totalDegree ≤ Sweep.weight a :=
    (totalDegree_mul ..).trans (by simpa using he)
  have h₂ (k : ℕ) : (divisor i^k).totalDegree ≤ k :=
    (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left k (divisor_deg i))
  exact (totalDegree_mul ..).trans ((Nat.add_le_add h₁ (h₂ _)).trans_eq (Nat.add_sub_of_le (le_totalDegree ha)))

theorem homogeneous_eval (P : Boxes.CPoly n) (x : Space n) (h : den i x ≠ 0) :
    pol (homogeneous i P) x = den i x ^ P.totalDegree * pol P (change i x) := by
  have he : pol P (change i x) =
      ∑ a ∈ P.support, P.coeff a * ∏ j ∈ a.support, change i x j ^ a j := by
    unfold pol
    nth_rw 1 [P.as_sum]
    simp only [map_sum,eval_monomial,Finsupp.prod]
  rw [he,Finset.mul_sum]
  simp only [homogeneous,pol,map_sum,map_mul,map_pow,map_prod,eval_C]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hm : den i x ^ Sweep.weight a * den i x ^ (P.totalDegree-Sweep.weight a) = den i x ^ P.totalDegree := by
    rw [← pow_add,Nat.add_sub_of_le (show Sweep.weight a ≤ _ from le_totalDegree ha)]
  simp only [place_eval _ _ _ h,show eval x (divisor i) = den i x from pol_divisor i x,mul_pow,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [← hm]
  unfold Sweep.weight Finsupp.sum
  ring

def standard {P : Boxes.CPoly n} (hP : P ≠ 0) : Pull i P where
  Q := homogeneous i P
  k := P.totalDegree
  eqn := homogeneous_eval i P
  nonzero := by
    intro h
    have hn : den i 1 ≠ 0 := by cases i <;> simp [den]
    apply nonzero_poly hP 1
    filter_upwards [((den_poly i).analytic _).continuousAt.eventually_ne hn] with t ht
    have ht' : den i (change i t) ≠ 0 := by simp [ht]
    have h₀ := homogeneous_eval i P (change i t) ht'
    rw [h,change_change i t ht] at h₀
    exact (mul_eq_zero.mp (h₀.symm.trans (map_zero _))).resolve_left (pow_ne_zero _ ht')

theorem marked_degree {P : Boxes.CPoly n} (hp : P ≠ 0) :
    (standard i hp).mark.Q.totalDegree ≤ P.totalDegree+1 :=
  (totalDegree_mul ..).trans ((Nat.add_le_add (divisor_deg i) (homogeneous_deg i P)).trans_eq (add_comm ..))

end Projective

end Homogenize

/-!
## Compact lifting with a prescribed order bound
-/

section LocalBound

open AlgebraicChart

variable {n k D : ℕ} {g : Space n → Space n} {f : Space n → ℂ}

abbrev LowPiece (f : Space n → ℂ) (k : ℕ) := {B : Piece f // degree B.A.e ≤ k}

theorem compact_bounded {P : Boxes.CPoly n} (hP : P ≠ 0) (hd : P.totalDegree ≤ D)
    {K : Set (Space n)} (hc : IsCompact K) :
    ∃ s : Finset (LowPiece (pol P) (Bounds.bound n D)), ∀ x ∈ K, ∃ B ∈ s, x ∈ B.val.image := by
  apply finite_cover hc (fun B : LowPiece (pol P) (Bounds.bound n D) => B.val.image)
  intro U x _ hU
  obtain ⟨A,hA⟩ := Bounds.solvable n D P hP hd _ U id x hU
  obtain ⟨e,u,hu,hn,he⟩ := hA.1
  obtain ⟨B,hB,h⟩ := local_piece_exp A.regular A.dom hu hn he
  refine ⟨⟨B,by rw [hB]; exact hA.degree hu hn he⟩,?_⟩
  filter_upwards [A.agrees,A.tends.eventually h] with t ht h
  rwa [ht] at h

end LocalBound

/-!
## Compact lifting with the primitive-recursive exponent bound
-/

section UniformOrder

open AlgebraicChart Projective

variable {n : ℕ} {P : Boxes.CPoly n}

theorem uniform_order (hP : P ≠ 0) : ∃ s : Finset (Chart (pol P)),
    (∀ A ∈ s, degree A.e ≤ Bounds.bound n P.totalDegree) ∧ CompactLifting s := by
  classical
  let S i := standard i hP
  have hh i := compact_bounded (S i).nonzero (homogeneous_deg i P) (isCompact_closedBall (0 : Space n) 1)
  choose t hcov using hh
  let J := Σ i : Option (Fin n), {C // C ∈ t i}
  have he (j : J) := rechart_exp (S j.1) j.2.val.val.A
  choose B he' hB using he
  refine ⟨Finset.univ.image B,?_,fun K hK => ?_⟩
  · rintro A hA
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hA
    rw [he']
    exact j.2.val.property
  let D i := K ∩ {p | 1 ≤ ‖den i p‖}
  have hn i p (h : p ∈ D i) : den i p ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h.2)
  have hd i : IsCompact (change i '' D i) := by
    have hc : Continuous (den i) := continuous_iff_continuousAt.mpr (fun x => ((den_poly i).analytic x).continuousAt)
    exact (hK.inter_right (isClosed_le continuous_const hc.norm)).image_of_continuousOn
      (fun x hx => (cont i x (hn i x hx)).continuousWithinAt)
  let sub (j : J) := j.2.val.val.K ∩ evaluate j.2.val.val.A.π ⁻¹' (change j.1 '' D j.1)
  have hsub (j : J) : ∃ C : Piece (pol P), C.A = B j ∧
      change j.1 '' (evaluate j.2.val.val.A.π '' sub j) ⊆ C.image := by
    have hc : Continuous (evaluate j.2.val.val.A.π) :=
      continuous_iff_continuousAt.mpr fun x => ((PolyMap.evaluate _).analytic x).continuousAt
    apply hB j _ (j.2.val.val.compact.inter_right ((hd j.1).isClosed.preimage hc))
      (inter_subset_left.trans j.2.val.val.part)
    rintro p ⟨_,x,hx,h⟩
    rw [← h,den_change]
    exact inv_ne_zero (hn _ _ hx)
  choose C heq he using hsub
  refine ⟨Finset.univ.image C,?_,?_⟩
  · rintro c hc
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
    rw [heq]
    exact Finset.mem_image_of_mem _ hj
  intro x hx
  obtain ⟨i,hi,hi'⟩ := choose_chart x
  obtain ⟨A,hA,p,hp,heval⟩ := hcov i (change i x) (by simpa using hi')
  let j : J := ⟨i,A,hA⟩
  have hm : x ∈ D i := ⟨hx,hi⟩
  refine ⟨C j,Finset.mem_image_of_mem _ (Finset.mem_univ j),he j ?_⟩
  exact ⟨change i x,⟨p,⟨hp,x,hm,heval.symm⟩,heval⟩,change_change i x (hn i x hm)⟩

end UniformOrder

/-!
## Projective charts with bounded orders
-/

section ProjectiveBound

namespace Projective

variable {n : ℕ}

theorem atlas_bound {P : Boxes.CPoly n} (hP : P ≠ 0) : ∃ A : Atlas P, ∀ j, degree (A.W j).B.A.e ≤ Bounds.bound n (P.totalDegree+1) ∧
    (A.W j).p.k = P.totalDegree := by
  classical
  let S i := standard i hP
  have hh i := compact_bounded (S i).mark.nonzero (marked_degree i hP) (isCompact_closedBall (0 : Space n) 1)
  choose t hcov using hh
  let J := Σ i : Option (Fin n), {C // C ∈ t i}
  let e := Fintype.equivFin J
  let W (j : J) : Window P := ⟨j.1,S j.1,j.2.val.val⟩
  refine ⟨⟨Fintype.card J,fun i => W (e.symm i),fun x hx => ?_⟩,
    fun j => ⟨(e.symm j).2.val.property,rfl⟩⟩
  obtain ⟨i,hi,hi'⟩ := choose_chart x
  have hn := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hi)
  obtain ⟨A,hA,p,hp,heval⟩ := hcov i (change i x) (by simpa using hi')
  let j : J := ⟨i,A,hA⟩
  refine ⟨e j,?_⟩
  simp only [Equiv.symm_apply_apply]
  have hy : (W j).y p = change i x := heval
  have ht : (W j).target p = x := by rw [Window.target_eq,hy]; exact change_change i x hn
  refine ⟨p,⟨hp,((W j).good_iff (A.val.part hp)).mpr ?_⟩,ht⟩
  rw [hy,ht]
  exact ⟨by change den i (change i x) ≠ 0; simp [hn],hx⟩


end Projective

/-- The same primitive-recursive function bounds the monomial orders on
the affine and projective lists. The latter also marks infinity. -/
structure OrderClaims : Prop where
  bound : Primrec₂ Bounds.bound
  affine : ∀ (n : ℕ) (P : Boxes.CPoly n), P ≠ 0 →
    ∃ s : Finset (Chart (pol P)), (∀ A ∈ s, degree A.e ≤ Bounds.bound n P.totalDegree) ∧ CompactLifting s
  projective : ∀ (n : ℕ) (P : Boxes.CPoly n), P ≠ 0 →
    ∃ A : Projective.Atlas P, ∀ j, degree (A.W j).B.A.e ≤ Bounds.bound n (P.totalDegree+1) ∧
      (A.W j).p.k = P.totalDegree

theorem order_verified : OrderClaims :=
  ⟨Bounds.bound_pr,fun _ _ h => uniform_order h,fun _ _ h => Projective.atlas_bound h⟩

end ProjectiveBound

end
end SharpPeriods.Alteration
