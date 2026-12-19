module

public import PeriodGeometry.Monodromy
public import PeriodDomains.Signs

@[expose] public section

/-!
# Sector projections with different cycles on different components

Partition the Cartesian test variables before projecting. A cycle
vector constant on each connected component of the test set has
uniform cost, with no injectivity condition on the projection.
-/

noncomputable section

set_option autoImplicit false

open Set SharpLN SharpLN.LN SharpLN.Delineation MvPolynomial
open SharpPeriods.Exponential

namespace SharpPeriods.Boxes.SectorTests

variable {v n s m l r q h a b d B D : ℕ}
  (P : SectorTests v n m l h a b) (A : Angles n s q)
  (Y : MonodromySolution n s l r 16) (H : ComplexSystem n m s d B 16)

def tests (y : RealSpace v) (x : RealSpace (n+n)) : RealSpace a :=
  fun i => (eval (A.parameters H.inner y x) (P.test i)).re

def varying (c : RealSpace a → Fin r → ℂ) (W : Set (RealSpace a)) : Set (RealSpace v) :=
  {y | ∃ x ∈ realBox (n+n) s, P.tests A H y x ∈ W ∧
    ∀ i, eval (A.parameters H.inner y x) (P.left i) =
      ∑ j, c (P.tests A H y x) j *
        ∑ k, eval (A.parameters H.inner y x) (P.row i k) * Y.value (A.logPoint x) k j}

def branchDegree (s l r B b a D : ℕ) :=
  ((D+2)^cadExponent a) * (horizontalDegree s l r B 1 b 0 + 1)

theorem varying_cost {c : RealSpace a → Fin r → ℂ} {W : Set (RealSpace a)}
    (hc : LeftCoefficients H Y.left) (hm : Commuting Y.monodromy)
    (he : ∀ i, CircleSpectrum (Y.monodromy i))
    (hw : FiberDescent.SignBudget id W D)
    (hp : ∀ x ∈ W, ∀ y ∈ connectedComponentIn W x, c y = c x) :
    Psi v (P.varying A Y H c W) (horizontalFormat n m s l r d B 1 (a+1) v)
      (branchDegree s l r B b a D) := by
  classical
  obtain ⟨p,h₁,h₂,hp'⟩ := hw
  obtain ⟨t,ht,hb,hcon⟩ := cylindrical p ⟨h₁,h₂⟩
  have hinv := (show Invariant p W from hp').mono ht
  let I := range (region t)
  let _ : Fintype I := (regions_finite t).fintype
  choose z hz using fun i : I => i.prop
  let S := Finset.univ.filter (fun i : I => z i ∈ W)
  let part := fun i : I => P.continued A Y H (c (z i)) (region t (z i))
  have hi (i : I) (h : i ∈ S) (w : RealSpace a) (hw : w ∈ region t (z i)) :
      w ∈ W ∧ c w = c (z i) := by
    have hh : z i ∈ W := (Finset.mem_filter.mp h).2
    have hsub : region t (z i) ⊆ W := fun y hy => (hinv _ _ hy).mp hh
    exact ⟨hsub hw,hp _ hh _ ((hcon.connected _).subset_connectedComponentIn (reg_refl _ _) hsub hw)⟩
  have hset : P.varying A Y H c W = ⋃ i ∈ S, part i := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨x,hx,hw,he⟩
      let w := P.tests A H y x
      let i : I := ⟨region t w,mem_range_self _⟩
      have hr : w ∈ region t (z i) := by rw [hz]; exact reg_refl _ _
      have hs : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hinv _ _ hr).mpr hw⟩
      change ∀ j, _ = ∑ k, c w k * _ at he
      rw [(hi i hs w hr).2] at he
      exact ⟨i,hs,x,hx,hr,he⟩
    · rintro ⟨i,hs,x,hx,hw,he⟩
      obtain ⟨hW,hc⟩ := hi i hs (P.tests A H y x) hw
      exact ⟨x,hx,hW,by rw [hc]; exact he⟩
  let F := horizontalFormat n m s l r d B 1 (a+1) v
  let E := horizontalDegree s l r B 1 b 0
  have hpart (i) : Psi v (part i) F (E + 2*testBudget t) := by
    have hw : Psi a (region t (z i)) (a+1) (2*testBudget t) := signRegion_cost t (z i) id
    exact (P.continued_cost A Y H _ _ hc hm he hw).enlarge le_rfl (by unfold E horizontalDegree; omega)
  rw [hset]
  have hv : v ≤ F := Nat.le_add_left ..
  refine (union_cost S part _ hv (fun i _ => hpart i)).enlarge le_rfl ?_
  have hS : S.card ≤ I.ncard := by
    simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using Finset.card_le_univ S
  have hcost : 2 * (I.ncard * testBudget t) ≤ (D+2)^cadExponent a :=
    (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)).trans (levelCost_le le_rfl hb)
  have hcnt : I.ncard ≤ (D+2)^cadExponent a :=
    (Nat.le_mul_of_pos_right _ (testBudget_pos t)).trans ((by omega : _ ≤ 2*(I.ncard * testBudget t)).trans hcost)
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  calc
    _ ≤ I.ncard*(E+2*testBudget t) := Nat.mul_le_mul_right _ hS
    _ = I.ncard*E + 2*(I.ncard*testBudget t) := by ring
    _ ≤ (D+2)^cadExponent a*E + (D+2)^cadExponent a := Nat.add_le_add (Nat.mul_le_mul_right _ hcnt) hcost
    _ = _ := by unfold branchDegree E; ring

end SharpPeriods.Boxes.SectorTests