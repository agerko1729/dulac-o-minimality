module

public import PeriodRoots.Transfer
public import PeriodVolumes.Universal

@[expose] public section

/-!
# A global graph bound in the coefficients of univariate polynomials
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset Set Volumes Boxes

variable {d l f e : ℕ}

def format (d l f : ℕ) := f + (arity 1 d l + 1)
def degree (d l e : ℕ) := (order d l)^(order d l) * (e + 2*(d+1))

theorem cost {p : Test d l} (hd : 0 < d) (h : Usable p)
    (hc : ∀ M : Mask (l+2) d, Psi _ (M.liftGraph p) f e) :
    Psi _ (weightedGraph (genericSet p)) (format d l f) (degree d l e) := by
  have he (M : Mask (l+2) d) : Psi _ (M.output '' M.domain p)
      (format d l f) (e+2*(d+1)) := by
    rw [← M.image p hd h]
    simpa only [max_eq_right (by omega : 1 ≤ d+1),format] using rep_image (hc M) M.push_poly
  have hu := (finite_sum_cost Finset.univ _ (fun _ => e+2*(d+1))
    (show _ ≤ format d l f from Nat.le_add_left ..) (fun M _ => he M)).2
  have hr : Fintype.card (Mask (l+2) d) ≤ (order d l)^(order d l) := by
    simpa using Fintype.card_le_of_injective (fun M : Mask (l+2) d => M.val) Subtype.val_injective
  simp only [Finset.mem_univ,iUnion_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hu
  rw [union_eq p h]
  exact hu.enlarge le_rfl (Nat.mul_le_mul_right _ hr)

def GenericClaims : Prop :=
  ∀ d l, 0 < d → ∃ (p : Test d l) (f e : ℕ), p.totalDegree ≤ testCap d l ∧
    Usable p ∧ Dense (genericSet p) ∧ IsOpen (genericSet p) ∧
      Psi _ (weightedGraph (genericSet p)) f e ∧ WeightedEstimate 1 d l f e

theorem generic_verified : GenericClaims := by
  intro d l hd
  obtain ⟨p,hp,h⟩ := exists_test d l hd
  choose f e he using fun M : Mask (l+2) d => M.graph p h
  have ht := cost (f := Finset.univ.sup f) (e := Finset.univ.sup e) hd h
    (fun M => (he M).enlarge (Finset.le_sup (mem_univ M)) (Finset.le_sup (mem_univ M)))
  exact ⟨p,_,_,hp,h,generic_dense p h.1,generic_open p,ht,_,generic_dense p h.1,ht⟩

end SharpPeriods.Roots
