module

public import PeriodElimination.Families
public import PeriodHeight.Minors

@[expose] public section

/-!
# Integer Gram tests for degrees and root counts
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Elimination

open scoped BigOperators

open SharpLN.Delineation SharpPeriods.Height Finset Polynomial

variable {n d a k : ℕ} {p : Family (Fin n)}

theorem column_bound (h : Tall p a) (hd : SharpLN.Delineation.Bounded p d) :
    Entries (columns p d k) d (a*(d+1)) := by
  intro i j
  refine ⟨columns_degree p hd.base i j,?_⟩
  cases j with
  | inl j =>
    dsimp only [columns,Sum.elim_inl]
    rw [coeff_X_pow_mul']
    split
    · exact (h _).mono (Nat.le_mul_of_pos_right _ (by omega))
    · exact Bound.zero _
  | inr j =>
    dsimp only [columns,Sum.elim_inr]
    rw [coeff_X_pow_mul']
    split
    · exact h.der hd.vertical _
    · exact Bound.zero _

def testSize (d a : ℕ) := Entries.minor (2*(d+1)) (2*(d+1)*(a*(d+1))^2)

theorem test_bound (h : Tall p a) (hd : SharpLN.Delineation.Bounded p d) (hk : k ≤ d+1) :
    Bound (SharpLN.Delineation.test p d k) (testSize d a) := by
  have hc := column_bound (k := k) h hd
  have ht := (hc.transpose.mul hc).det
  simp only [Fintype.card_sum,Fintype.card_fin,← pow_two] at ht
  refine ht.2.mono ?_
  unfold testSize Entries.minor
  have he : k+k ≤ 2*(d+1) := by omega
  have hg : k+d+1 ≤ 2*(d+1) := by omega
  exact Nat.mul_le_mul (Nat.factorial_le he)
    ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ hg)) _).trans
      (Nat.pow_le_pow_right (by omega) he))

theorem survey_bound (h : Tall p a) (hd : SharpLN.Delineation.Bounded p d)
    {q} (hq : q ∈ survey p d) : Bound q (a+testSize d a) := by
  classical
  simp only [survey,mem_union,mem_image,mem_range] at hq
  rcases hq with ⟨j,_,rfl⟩ | ⟨j,hj,rfl⟩
  · exact (h j).mono (Nat.le_add_right ..)
  · exact (test_bound h hd (by omega)).mono (Nat.le_add_left ..)

def pairSize (d a : ℕ) := (2*d+1)*(a*a)+a

theorem products_bound {P : Finset (Family (Fin n))}
    (hg : ∀ p ∈ P, SharpLN.Delineation.Bounded p d) (ht : ∀ p ∈ P, Tall p a)
    (hp : p ∈ products P) :
    SharpLN.Delineation.Bounded p (2*d) ∧ Tall p (pairSize d a) := by
  classical
  simp only [products,mem_union,mem_image,mem_product] at hp
  rcases hp with h | h
  · exact ⟨(hg p h).mono (by omega),(ht p h).mono (Nat.le_add_left ..)⟩
  obtain ⟨⟨p,q⟩,⟨hu,hv⟩,rfl⟩ := h
  have he : SharpLN.Delineation.Bounded (p*q) (2*d) := by rw [two_mul]; exact (hg p hu).mul (hg q hv)
  exact ⟨he,((ht _ hu).mul (ht _ hv) he.vertical).mono (Nat.le_add_right ..)⟩

def projection (d a : ℕ) :=
  let b := pairSize (d+1) (liftSize d a)
  b+testSize (2*(d+1)) b

theorem project_bound {s : Finset (Base (Fin (n+1)))}
    (hd : ∀ p ∈ s, p.totalDegree ≤ d) (hb : ∀ p ∈ s, Bound p a)
    {q} (hq : q ∈ project (lifting s d) (d+1)) : Bound q (projection d a) := by
  classical
  simp only [SharpLN.Delineation.project,mem_biUnion] at hq
  obtain ⟨p,hp,hs⟩ := hq
  obtain ⟨h,g⟩ := products_bound (fun _ h => lifting_degree hd h) (fun _ h => lift_tall hd hb h) hp
  exact survey_bound g h hs

end SharpPeriods.Elimination
